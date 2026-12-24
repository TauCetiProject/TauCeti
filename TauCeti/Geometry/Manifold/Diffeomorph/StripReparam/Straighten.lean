/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Straightening a diffeomorphism along strips onto a given embedding

Let `U ⊆ M` be open, and let `c` and `F` be partial diffeomorphisms from `M × M` to a manifold `X`,
both defined on the two strips `M × U` and `U × M`. They **have the same strip leaves over `U`**
(`TauCeti.SameStripLeaves U c F`) when each horizontal leaf `M × {w}` with `w ∈ U`, and each
vertical leaf `{z} × M` with `z ∈ U`, has the same image in `X` under `c` and under `F`. The two
maps may parametrize the common leaves differently, and `X` need not be a product.

This is the situation in Gromov's recognition of the standard symplectic `ℝ⁴`. There `X` is the
compact manifold obtained by capping off a symplectic four-manifold standard at infinity, `c` is
the inclusion of a neighbourhood of the two spheres at infinity of `S² × S²`, and `F` is the
diffeomorphism `S² × S² → X` built from the two families of holomorphic spheres. Near infinity both
families consist of the leaves of `c`, but `F` parametrizes them by intersection points with
the other family and not by the coordinates of `c`. To compare `X` with `S² × S²` relative to the
end, `F` has to be changed so that it equals `c` near the two spheres at infinity.

**The transition map.** On the strips, `c⁻¹ ∘ F` is a bijection of the strips onto themselves
preserving each leaf over `U`. Extended by the identity it is the **strip transition map**
`TauCeti.stripTransition U c F`, a bijection of `M × M` which preserves the strip leaves
(`TauCeti.SameStripLeaves.preservesStripLeaves_stripTransition`) and has inverse
`stripTransition U F c` (`TauCeti.SameStripLeaves.leftInverse_stripTransition`). It is smooth on the
strips, but usually not continuous across their boundary.

**The straightening.** Let `ρ` be a smooth self-map of `M` which maps `U` into itself and fixes
every point outside a closed set `K ⊆ U`. Write `e = stripTransition U c F`. Although `e` is
discontinuous, the composite

`G = e⁻¹ ∘ stripReparam U ρ e`

of its inverse with its strip reparametrization is a diffeomorphism of `M × M`
(`TauCeti.SameStripLeaves.straighten`): it is smooth on the strips, and it fixes every
point both of whose coordinates `ρ` fixes, in particular every point near the complement of the
strips (`TauCeti.SameStripLeaves.straighten_of_apply_eq`). Precomposing `F` with `G` replaces the
parameter of each family of leaf maps by its image under `ρ`: on the strips
`F ∘ G = c ∘ stripReparam U ρ e` (`TauCeti.SameStripLeaves.apply_straighten`), and elsewhere
`F ∘ G = F`. If `ρ` collapses a set `D ⊆ U` to a point `x₀`, and `F = c` on the two leaves through
`x₀`, then `F ∘ G = c` on `(M × D) ∪ (D × M)`
(`TauCeti.SameStripLeaves.apply_straighten_of_mem`).

For `X = M × M` and `c` the identity, `F ∘ G` is the strip reparametrization of `F` itself.

## Main definitions

* `TauCeti.SameStripLeaves`: two maps from `M × M` have the same images of the strip leaves.
* `TauCeti.stripTransition`: the transition map between them on the strips.
* `TauCeti.SameStripLeaves.straighten`: the diffeomorphism of `M × M` straightening `F` onto `c`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, proof of Theorem 9.4.7 (ii).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace TauCeti

section Leaves

variable {M X : Type*} {U : Set M} {c F : M × M → X}

/-- Two maps `c` and `F` from `M × M` **have the same strip leaves over `U`** when each horizontal
leaf `M × {w}` with `w ∈ U`, and each vertical leaf `{z} × M` with `z ∈ U`, has the same image
under both. The parametrizations of the common images may differ. -/
structure SameStripLeaves (U : Set M) (c F : M × M → X) : Prop where
  /-- The images of the horizontal leaves over `U` agree. -/
  image_horizontal : ∀ w ∈ U, F '' (univ ×ˢ {w}) = c '' (univ ×ˢ {w})
  /-- The images of the vertical leaves over `U` agree. -/
  image_vertical : ∀ z ∈ U, F '' ({z} ×ˢ univ) = c '' ({z} ×ˢ univ)

/-- Having the same strip leaves is a symmetric relation. -/
theorem SameStripLeaves.symm (h : SameStripLeaves U c F) :
    SameStripLeaves U F c :=
  ⟨fun w hw ↦ (h.image_horizontal w hw).symm, fun z hz ↦ (h.image_vertical z hz).symm⟩

/-- Having the same strip leaves passes to smaller sets of parameters. -/
theorem SameStripLeaves.mono (h : SameStripLeaves U c F)
    {V : Set M} (hVU : V ⊆ U) : SameStripLeaves V c F :=
  ⟨fun w hw ↦ h.image_horizontal w (hVU hw), fun z hz ↦ h.image_vertical z (hVU hz)⟩

end Leaves

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] {n : ℕ∞ω}
  {U K D : Set M} {ρ : M → M} {p : M × M} {z w x₀ : M}

open scoped Classical in
/-- The **strip transition map** between two partial diffeomorphisms `c` and `F` from `M × M`: it is
`c⁻¹ ∘ F` on the two strips `M × U` and `U × M`, and the identity elsewhere. It is intended for maps
with the same strip leaves over `U` (`TauCeti.SameStripLeaves`), defined on the strips. -/
noncomputable def stripTransition (U : Set M) (c F : PartialDiffeomorph (I.prod I) J (M × M) X n)
    (p : M × M) : M × M :=
  if p ∈ univ ×ˢ U ∪ U ×ˢ univ then c.symm (F p) else p

variable {c F : PartialDiffeomorph (I.prod I) J (M × M) X n}

theorem stripTransition_of_mem (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) :
    stripTransition U c F p = c.symm (F p) :=
  ite_eq_left hp

theorem stripTransition_of_notMem (hp : p ∉ univ ×ˢ U ∪ U ×ˢ univ) :
    stripTransition U c F p = p :=
  ite_eq_right hp

/-- The transition map fixes every point of the strips where `F` and `c` agree. -/
theorem stripTransition_of_apply_eq (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source)
    (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) (hpc : F p = c p) :
    stripTransition U c F p = p := by
  rw [stripTransition_of_mem hp, hpc]
  exact c.symm_apply_apply (hc hp)

namespace SameStripLeaves

/-- On a horizontal leaf `M × {w}` over `U`, the transition map keeps the second coordinate, and `c`
takes its value to `F (z, w)`. -/
private theorem stripTransition_right (h : SameStripLeaves U c F)
    (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source) (hw : w ∈ U) (z : M) :
    (stripTransition U c F (z, w)).2 = w ∧ c (stripTransition U c F (z, w)) = F (z, w) := by
  obtain ⟨⟨z', w'⟩, ⟨-, hw'⟩, hz'⟩ := (h.image_horizontal w hw).subset
    (mem_image_of_mem F (show (z, w) ∈ univ ×ˢ {w} from ⟨mem_univ z, rfl⟩))
  obtain rfl : w' = w := hw'
  have h' : stripTransition U c F (z, w') = (z', w') := by
    rw [stripTransition_of_mem (Or.inl ⟨mem_univ z, hw⟩), ← hz']
    exact c.symm_apply_apply (hc (Or.inl ⟨mem_univ z', hw⟩))
  exact ⟨by rw [h'], by rw [h', hz']⟩

/-- On a vertical leaf `{z} × M` over `U`, the transition map keeps the first coordinate, and `c`
takes its value to `F (z, w)`. -/
private theorem stripTransition_left (h : SameStripLeaves U c F)
    (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source) (hz : z ∈ U) (w : M) :
    (stripTransition U c F (z, w)).1 = z ∧ c (stripTransition U c F (z, w)) = F (z, w) := by
  obtain ⟨⟨z', w'⟩, ⟨hz', -⟩, hw'⟩ := (h.image_vertical z hz).subset
    (mem_image_of_mem F (show (z, w) ∈ {z} ×ˢ univ from ⟨rfl, mem_univ w⟩))
  obtain rfl : z' = z := hz'
  have h' : stripTransition U c F (z', w) = (z', w') := by
    rw [stripTransition_of_mem (Or.inr ⟨hz, mem_univ w⟩), ← hw']
    exact c.symm_apply_apply (hc (Or.inr ⟨hz, mem_univ w'⟩))
  exact ⟨by rw [h'], by rw [h', hw']⟩

variable (h : SameStripLeaves U c F) (hc : univ ×ˢ U ∪ U ×ˢ univ ⊆ c.source)
  (hF : univ ×ˢ U ∪ U ×ˢ univ ⊆ F.source)

include h hc

/-- The transition map between two maps with the same strip leaves preserves the strip leaves. -/
theorem preservesStripLeaves_stripTransition : PreservesStripLeaves U (stripTransition U c F) :=
  ⟨fun z _ hw ↦ (h.stripTransition_right hc hw z).1,
    fun _ hz w ↦ (h.stripTransition_left hc hz w).1⟩

/-- On the strips, `c` composed with the transition map is `F`. -/
theorem apply_stripTransition (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) :
    c (stripTransition U c F p) = F p := by
  obtain ⟨z, w⟩ := p
  rcases hp with ⟨-, hw⟩ | ⟨hz, -⟩
  · exact (h.stripTransition_right hc hw z).2
  · exact (h.stripTransition_left hc hz w).2

/-- The transition map sends the strips into themselves. -/
theorem mapsTo_stripTransition :
    MapsTo (stripTransition U c F) (univ ×ˢ U ∪ U ×ˢ univ) (univ ×ˢ U ∪ U ×ˢ univ) :=
  (h.preservesStripLeaves_stripTransition hc).mapsTo_strips

include hF

/-- The transition maps from `F` to `c` and from `c` to `F` are mutually inverse. -/
theorem leftInverse_stripTransition :
    LeftInverse (stripTransition U F c) (stripTransition U c F) := by
  intro p
  by_cases hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ
  · rw [stripTransition_of_mem (h.mapsTo_stripTransition hc hp), h.apply_stripTransition hc hp]
    exact F.symm_apply_apply (hF hp)
  · rw [stripTransition_of_notMem (c := c) hp, stripTransition_of_notMem hp]

/-- The transition map is smooth on the strips. -/
theorem contMDiffOn_stripTransition :
    ContMDiffOn (I.prod I) (I.prod I) n (stripTransition U c F) (univ ×ˢ U ∪ U ×ˢ univ) := by
  refine (c.symm.contMDiffOn.comp (F.contMDiffOn.mono hF) fun p hp ↦ ?_).congr
    fun p hp ↦ stripTransition_of_mem hp
  rw [mem_preimage, ← h.apply_stripTransition hc hp]
  exact c.map_source (hc (h.mapsTo_stripTransition hc hp))

/-! ### The straightening diffeomorphism -/

/-- Where `ρ` fixes both coordinates of `p`, it fixes both coordinates of the image of `p` under the
transition map that lie in `U`, so the straightening fixes `p`. -/
private theorem stripTransition_stripReparam_of_apply_eq (hp₁ : ρ p.1 = p.1) (hp₂ : ρ p.2 = p.2) :
    stripTransition U F c (stripReparam U ρ (stripTransition U c F) p) = p := by
  rw [← Prod.mk.eta (p := p),
    stripReparam_of_apply_eq (h.preservesStripLeaves_stripTransition hc) hp₁ hp₂]
  exact h.leftInverse_stripTransition hc hF _

/-- If `ρ` fixes every point outside `K ⊆ U`, the inverse of the straightening fixes the points
neither of whose coordinates lies in `K`. -/
private theorem stripReparam_stripTransition_of_notMem (hKU : K ⊆ U) (hρK : ∀ x ∉ K, ρ x = x)
    (hp₁ : p.1 ∉ K) (hp₂ : p.2 ∉ K) :
    stripReparam U ρ (stripTransition U F c) (stripTransition U c F p) = p := by
  have hinv := h.leftInverse_stripTransition hc hF p
  have hleaf := h.symm.preservesStripLeaves_stripTransition hF
  -- Neither coordinate of the image lies in `K`, since the inverse preserves the leaves over `K`.
  have hleafK : PreservesStripLeaves K (stripTransition U F c) :=
    ⟨fun z w hw ↦ hleaf.snd_apply_of_mem z w (hKU hw),
      fun z hz w ↦ hleaf.fst_apply_of_mem z (hKU hz) w⟩
  obtain ⟨hq₁, hq₂⟩ := hleafK.mapsTo_compl_prod_of_leftInverse
    (h.leftInverse_stripTransition hc hF) (show p ∈ Kᶜ ×ˢ Kᶜ from ⟨hp₁, hp₂⟩)
  rw [← Prod.mk.eta (p := stripTransition U c F p),
    stripReparam_of_apply_eq hleaf (hρK _ hq₁) (hρK _ hq₂)]
  exact hinv

omit h hc hF in
/-- A self-map of `M × M` which is smooth on the strips over `U` and fixes the points neither of
whose coordinates lies in a closed subset `K` of `U` is smooth. -/
private theorem contMDiff_of_contMDiffOn_strips {G : M × M → M × M} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hG : ContMDiffOn (I.prod I) (I.prod I) n G (univ ×ˢ U ∪ U ×ˢ univ))
    (hGK : ∀ p : M × M, p.1 ∉ K → p.2 ∉ K → G p = p) : ContMDiff (I.prod I) (I.prod I) n G :=
  contMDiff_of_contMDiffOn_union_of_isOpen (t := Kᶜ ×ˢ Kᶜ) hG
    (contMDiffOn_id.congr fun p hp ↦ hGK p hp.1 hp.2)
    (eq_univ_of_forall fun p ↦ by
      by_cases h₁ : p.1 ∈ K
      · exact Or.inl (Or.inr ⟨hKU h₁, mem_univ _⟩)
      by_cases h₂ : p.2 ∈ K
      · exact Or.inl (Or.inl ⟨mem_univ _, hKU h₂⟩)
      exact Or.inr ⟨h₁, h₂⟩)
    ((isOpen_univ.prod hU).union (hU.prod isOpen_univ))
    (hK.isOpen_compl.prod hK.isOpen_compl)

/-- **The straightening diffeomorphism.** Let `c` and `F` be `C^n` partial diffeomorphisms from
`M × M` to `X`, defined on the strips over the open set `U` and with the same strip leaves over
`U`, and let `ρ` be a `C^n` self-map of `M` mapping `U` into itself and fixing every point outside a
closed set `K ⊆ U`. The straightening is the diffeomorphism `e⁻¹ ∘ stripReparam U ρ e` of
`M × M`, for the transition map `e = c⁻¹ ∘ F` on the strips. On the strips `F ∘ straighten` is
`c ∘ stripReparam U ρ e` (`TauCeti.SameStripLeaves.apply_straighten`), and the straightening
fixes every point both of whose coordinates `ρ` fixes
(`TauCeti.SameStripLeaves.straighten_of_apply_eq`). -/
noncomputable def straighten (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hρ : ContMDiff I I n ρ) (hρK : ∀ x ∉ K, ρ x = x) (hρU : MapsTo ρ U U) :
    (M × M) ≃ₘ^n⟮I.prod I, I.prod I⟯ (M × M) where
  toFun p := stripTransition U F c (stripReparam U ρ (stripTransition U c F) p)
  invFun p := stripReparam U ρ (stripTransition U F c) (stripTransition U c F p)
  left_inv p := by
    beta_reduce
    rw [h.symm.leftInverse_stripTransition hF hc,
      leftInverse_stripReparam (h.symm.preservesStripLeaves_stripTransition hF)
        (h.preservesStripLeaves_stripTransition hc) hρU (h.leftInverse_stripTransition hc hF)]
  right_inv p := by
    beta_reduce
    rw [leftInverse_stripReparam (h.preservesStripLeaves_stripTransition hc)
        (h.symm.preservesStripLeaves_stripTransition hF) hρU
        (h.symm.leftInverse_stripTransition hF hc), h.leftInverse_stripTransition hc hF]
  contMDiff_toFun := by
    have hleaf := h.preservesStripLeaves_stripTransition hc
    refine contMDiff_of_contMDiffOn_strips hU hK hKU
      ((h.symm.contMDiffOn_stripTransition hF hc).comp
        ((h.contMDiffOn_stripTransition hc hF).stripReparam hleaf hU hρ.contMDiffOn hρU) ?_)
      fun p hp₁ hp₂ ↦ h.stripTransition_stripReparam_of_apply_eq hc hF (hρK _ hp₁) (hρK _ hp₂)
    exact hleaf.stripReparam.mapsTo_strips
  contMDiff_invFun := contMDiff_of_contMDiffOn_strips hU hK hKU
    (((h.symm.contMDiffOn_stripTransition hF hc).stripReparam
      (h.symm.preservesStripLeaves_stripTransition hF) hU hρ.contMDiffOn hρU).comp
        (h.contMDiffOn_stripTransition hc hF) (h.mapsTo_stripTransition hc))
    fun _ hp₁ hp₂ ↦ h.stripReparam_stripTransition_of_notMem hc hF hKU hρK hp₁ hp₂

variable (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (hρ : ContMDiff I I n ρ)
  (hρK : ∀ x ∉ K, ρ x = x) (hρU : MapsTo ρ U U)

/-- The straightening is the inverse transition map composed with the strip reparametrization of
the transition map. -/
@[simp]
theorem coe_straighten : ⇑(h.straighten hc hF hU hK hKU hρ hρK hρU) =
    stripTransition U F c ∘ stripReparam U ρ (stripTransition U c F) :=
  (rfl)

/-- The inverse of the straightening is the strip reparametrization of the inverse transition map
composed with the transition map. -/
@[simp]
theorem coe_straighten_symm : ⇑(h.straighten hc hF hU hK hKU hρ hρK hρU).symm =
    stripReparam U ρ (stripTransition U F c) ∘ stripTransition U c F :=
  (rfl)

/-- The straightening fixes every point both of whose coordinates `ρ` fixes. -/
theorem straighten_of_apply_eq (hp₁ : ρ p.1 = p.1) (hp₂ : ρ p.2 = p.2) :
    h.straighten hc hF hU hK hKU hρ hρK hρU p = p :=
  h.stripTransition_stripReparam_of_apply_eq hc hF hp₁ hp₂

/-- **The straightened map on the strips**: there `F ∘ straighten` is `c` composed with the strip
reparametrization of the transition map. -/
theorem apply_straighten (hp : p ∈ univ ×ˢ U ∪ U ×ˢ univ) :
    F (h.straighten hc hF hU hK hKU hρ hρK hρU p) =
      c (stripReparam U ρ (stripTransition U c F) p) :=
  h.symm.apply_stripTransition hF
    ((h.preservesStripLeaves_stripTransition hc).stripReparam.mapsTo_strips hp)

/-- **The straightened map equals `c` on the strips over `D`**: if `ρ` collapses `D ⊆ U` to a
point `x₀`, and `F = c` on the horizontal and on the vertical leaf through `x₀`, then
`F ∘ straighten = c` on `(M × D) ∪ (D × M)`. -/
theorem apply_straighten_of_mem (hDU : D ⊆ U) (hρD : ∀ x ∈ D, ρ x = x₀)
    (hF₁ : ∀ z, F (z, x₀) = c (z, x₀)) (hF₂ : ∀ w, F (x₀, w) = c (x₀, w))
    (hp : p ∈ univ ×ˢ D ∪ D ×ˢ univ) :
    F (h.straighten hc hF hU hK hKU hρ hρK hρU p) = c p := by
  have hpU : p ∈ univ ×ˢ U ∪ U ×ˢ univ :=
    union_subset_union (prod_mono_right hDU) (prod_mono_left hDU) hp
  rw [h.apply_straighten hc hF hU hK hKU hρ hρK hρU hpU]
  obtain ⟨z, w⟩ := p
  rcases hp with ⟨-, hw⟩ | ⟨hz, -⟩
  · have hx₀ : x₀ ∈ U := hρD w hw ▸ hρU (hDU hw)
    rw [stripReparam_of_mem_right_of_mem hDU hρD (fun z ↦ stripTransition_of_apply_eq hc
      (Or.inl ⟨mem_univ z, hx₀⟩) (hF₁ z)) hw]
  · have hx₀ : x₀ ∈ U := hρD z hz ▸ hρU (hDU hz)
    rw [stripReparam_of_mem_left_of_mem (h.preservesStripLeaves_stripTransition hc) hDU hρD
      (fun w ↦ stripTransition_of_apply_eq hc (Or.inr ⟨hx₀, mem_univ w⟩) (hF₂ w)) hz]

end SameStripLeaves

end TauCeti
