/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient.Connection
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.Magnetic.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Prod

/-!
# Cotangent reduction at a value that is not coadjoint-invariant: the fibration map

Let a Lie group `G` act smoothly, freely and properly on a manifold `Q`, with orbit projection
`ρ : Q → Q ⧸ G` and cotangent moment map `⟨μ(q, p), ξ⟩ = p(ξ_Q(q))`
(`TauCeti.CotangentBundle.momentMap`). Fix any value `c ∈ 𝔤*`, with coadjoint stabilizer `G_c`.
When `c` is fixed by the coadjoint action, magnetic cotangent reduction identifies the reduced
space `μ⁻¹(c) / G` with `T*(Q ⧸ G)` (`TauCeti.CotangentBundle.magneticReducedSpaceDiffeomorph`).
For a general value, the fibration version of cotangent reduction describes the reduced space
`μ⁻¹(c) / G_c` instead as the fibre product

`T*(Q ⧸ G) ×_{Q ⧸ G} (Q ⧸ G_c)`

of the cotangent bundle of `Q ⧸ G` with the orbit space `Q ⧸ G_c`, which fibres over `Q ⧸ G` with
fibre the coadjoint orbit `G / G_c` of `c`. This file constructs the map from the level `μ⁻¹(c)`
onto this fibre product, and proves that its fibres are the `G_c`-orbits and that it is compatible
with the symplectic forms.

Choose a one-form `α` on `Q` that pairs every fundamental vector field with the constant `-c`,
`α(ξ_Q) = -c(ξ)`, and is invariant under `G_c`. For a principal connection `A` of the free action,
read on `Q` with `A(ξ_Q) = -ξ`, the one-form `α = ⟨c, A⟩` has both properties
(`ProperSMul.mapCoeff_orbitConnectionForm_apply_fundamentalVectorField`, and
`ProperSMul.mpullback_smul_mapCoeff_orbitConnectionForm` for the elements of `G_c`); unlike the
coadjoint-fixed case it is not invariant under all of `G`. Since connections exist, such a
one-form exists at every value `c` when `Q` is σ-compact
(`ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg`).

The **fibration reduction map** (`TauCeti.CotangentBundle.fibrationReductionMap`) of a map
`ρ_c : Q → B_c`, such as the orbit projection `Q → Q ⧸ G_c`, sends a covector `p` at `q` to

`(Φ (q, p), ρ_c q)`,

where `Φ` is the magnetic reduction map of `α` (`TauCeti.CotangentBundle.magneticReductionMap`):
`Φ (q, p)` is the unique covector `p'` at `ρ q` with `p + α_q = p' ∘ dρ_q`. Most statements are
made for maps `ρ` and `ρ_c` with the properties of the two orbit projections that they use. Let
`σ : B_c → B` be a map with `σ ∘ ρ_c = ρ`, such as `Q ⧸ G_c → Q ⧸ G`.

* **The fibre product.** The map lands in the fibre product `{(w, b) | π w = σ b}`
  (`TauCeti.CotangentBundle.proj_fst_fibrationReductionMap`), and the level `μ⁻¹(c)` maps onto
  it (`TauCeti.CotangentBundle.image_fibrationReductionMap_preimage_momentMap`): given `w` at
  `σ b` and a point `q` over `b`, the covector `w ∘ dρ_q - α_q` lies in `μ⁻¹(c)` and maps to
  `(w, b)`.
* **The fibres.** On `μ⁻¹(c)` the map is invariant under `G_c`
  (`TauCeti.CotangentBundle.fibrationReductionMap_smul`), and its fibres are exactly the
  `G_c`-orbits (`TauCeti.CotangentBundle.fibrationReductionMap_eq_fibrationReductionMap_iff`):
  if two covectors of the level have the same image, their base points lie in one `G_c`-orbit,
  and after moving one of them by `G_c`, two covectors at the same point with the same magnetic
  reduced covector are equal (`TauCeti.CotangentBundle.eq_of_magneticReductionMap_eq`).
* **The forms.** Let `β_c` be a two-form on `B_c` with `ρ_c^* β_c = dα`. For the orbit projection
  of `G_c` this is the magnetic term: `dα` is `G_c`-invariant and vanishes on the `G_c`-orbit
  directions, and it lives on `Q ⧸ G_c`, not on `Q ⧸ G`. Along every smooth family `f` in
  `μ⁻¹(c)` the fibration reduction map pulls the product form `pr₁^* ω_B + pr₂^* β_c` of
  `T*B × B_c` (`TauCeti.SmoothTwoForm.prod`) back to the canonical symplectic form of `T*Q`
  (`TauCeti.CotangentBundle.mpullback_fibrationReductionMap_comp_prod_symplecticForm`). Indeed the
  magnetic reduction map pulls `ω_B` back to `ω_Q - π^* dα`, and the second factor contributes
  `π^* ρ_c^* β_c = π^* dα`. So the form on the fibre product that corresponds to the reduced form
  is the restriction of `pr₁^* ω_B + pr₂^* β_c`.

For the orbit projections of a free proper action, the hypotheses on `ρ` hold and those on `ρ_c`
hold for the orbit projection of `G_c` on the level of sets; the fibre and image statements are
restated in the namespace `ProperSMul`. The descent of `dα` to `Q ⧸ G_c`, the manifold structure
of the fibre product and the descended diffeomorphism from the reduced space are not part of this
file.

## Main definitions

* `TauCeti.CotangentBundle.fibrationReductionMap I IB ρ ρc α`: the map
  `(q, p) ↦ (Φ (q, p), ρ_c q)` into `T*B × B_c`.

## Main results

* `TauCeti.CotangentBundle.image_fibrationReductionMap_preimage_momentMap`: the image of the
  level `μ⁻¹(c)` is the fibre product `T*B ×_B B_c`.
* `TauCeti.CotangentBundle.fibrationReductionMap_eq_fibrationReductionMap_iff`: on `μ⁻¹(c)` the
  fibres are the `G_c`-orbits.
* `TauCeti.CotangentBundle.mpullback_fibrationReductionMap_comp_prod_symplecticForm`: the map
  pulls `pr₁^* ω_B + pr₂^* β_c` back to the canonical symplectic form along the level.
* `ProperSMul.exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg`: on a σ-compact
  manifold a `G_c`-invariant one-form pairing the fundamental vector fields with `-c` exists.
* `ProperSMul.fibrationReductionMap_eq_fibrationReductionMap_iff_quotientMk`,
  `ProperSMul.image_fibrationReductionMap_preimage_momentMap_quotientMk`: the same for the orbit
  projections of `G` and of `G_c`.

## References

* Jerrold E. Marsden, Gerard Misiołek, Juan-Pablo Ortega, Matthew Perlmutter and Tudor S. Ratiu,
  *Hamiltonian Reduction by Stages*, Lecture Notes in Mathematics 1913, Springer, 2007, §2.3
  (cotangent bundle reduction, bundle version).
* Juan-Pablo Ortega and Tudor S. Ratiu, *Cotangent bundle reduction*, in *Encyclopedia of
  Mathematical Physics*, Elsevier, 2006 (the fibration version of cotangent reduction).
* Jerrold E. Marsden and Matthew Perlmutter, *The orbit bundle picture of cotangent bundle
  reduction*, C. R. Math. Acad. Sci. Soc. R. Can. 22 (2000), 33–54.
-/

public section

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q]
  {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {Bc : Type*} {ρ : Q → B} {ρc : Q → Bc}

/-! ### The fibration reduction map -/

section Map

variable [IsManifold I 1 Q]

variable (I IB ρ ρc) in
/-- The **fibration reduction map** of a one-form `α` on `Q`: a covector `p` at `q` goes to the
pair of its magnetic reduced covector along `ρ` (`TauCeti.CotangentBundle.magneticReductionMap`)
and the point `ρ_c q`. For the orbit projections `ρ` of `G` and `ρ_c` of the coadjoint stabilizer
`G_c` of a value `c`, and a `G_c`-invariant one-form `α` pairing the fundamental vector fields with
`-c`, it maps the level `μ⁻¹(c)` onto the fibre product `T*(Q ⧸ G) ×_{Q ⧸ G} (Q ⧸ G_c)`, with the
`G_c`-orbits as fibres. -/
def fibrationReductionMap (α : SmoothForm I Q ℝ 1) (z : CotangentBundle I Q) :
    CotangentBundle IB B × Bc :=
  (magneticReductionMap I IB ρ α z, ρc z.proj)

variable {α : SmoothForm I Q ℝ 1}

/-- The first component of the fibration reduction map is the magnetic reduction map. -/
@[simp]
theorem fst_fibrationReductionMap (z : CotangentBundle I Q) :
    (fibrationReductionMap I IB ρ ρc α z).1 = magneticReductionMap I IB ρ α z :=
  (rfl)

/-- The second component of the fibration reduction map is `ρ_c` of the base point. -/
@[simp]
theorem snd_fibrationReductionMap (z : CotangentBundle I Q) :
    (fibrationReductionMap I IB ρ ρc α z).2 = ρc z.proj :=
  (rfl)

/-- **The fibration reduction map lands in the fibre product.** If `σ ∘ ρ_c = ρ`, the base point of
the first component of the fibration reduction map is the image under `σ` of its second component.
-/
theorem proj_fst_fibrationReductionMap {σ : Bc → B} (hσ : ∀ q, σ (ρc q) = ρ q)
    (z : CotangentBundle I Q) :
    (fibrationReductionMap I IB ρ ρc α z).1.proj = σ (fibrationReductionMap I IB ρ ρc α z).2 := by
  simp [hσ]

end Map

/-! ### Smoothness and the forms -/

section Smooth

variable [IsManifold I ∞ Q] [IsManifold IB ∞ B] [I.Boundaryless] {α : SmoothForm I Q ℝ 1}
  {EBc HBc : Type*} [NormedAddCommGroup EBc] [NormedSpace ℝ EBc] [TopologicalSpace HBc]
  {IBc : ModelWithCorners ℝ EBc HBc} [TopologicalSpace Bc] [ChartedSpace HBc Bc]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {m : WithTop ℕ∞}

/-- **The fibration reduction map is smooth along smooth families.** If `ρ` is a smooth submersion
with boundaryless source and `ρ_c` is smooth, and `f` is a `C^m` family of covectors `p` at `q` such
that `p + α_q` vanishes on the vertical tangent vectors of `ρ`, then the family of images of `f x`
under the fibration reduction map is `C^m`. -/
theorem contMDiff_fibrationReductionMap_comp (hρ : IsSubmersion I IB ∞ ρ)
    (hρc : ContMDiff I IBc ∞ ρc) {f : X → CotangentBundle I Q}
    (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v + α.val (f x).proj ![v] = 0)
    (hm : m ≤ ∞) :
    ContMDiff IX ((IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)).prod IBc) m
      (fibrationReductionMap I IB ρ ρc α ∘ f) :=
  (contMDiff_magneticReductionMap_comp hρ hf hz hm).prodMk
    ((hρc.of_le hm).comp ((contMDiff_proj _).comp hf))

/-- **The reduced form of the fibration version of cotangent reduction.** Let `ρ` be a smooth
submersion with boundaryless source, `ρ_c` a smooth map and `β_c` a two-form on `B_c` with
`ρ_c^* β_c = dα`. Along a smooth family `f` of covectors `p` at `q` such that `p + α_q` vanishes on
the vertical tangent vectors of `ρ`, the fibration reduction map pulls the product form
`pr₁^* ω_B + pr₂^* β_c` of `T*B × B_c` back to the canonical symplectic form of `T*Q`. -/
theorem mpullback_fibrationReductionMap_comp_prod_symplecticForm [IsManifold IBc ∞ Bc]
    [IsManifold IX ∞ X] (hρ : IsSubmersion I IB ∞ ρ) (hρc : ContMDiff I IBc ∞ ρc)
    {βc : SmoothTwoForm IBc Bc} (hβc : SmoothForm.mpullback ρc hρc βc = mextDerivₗ I 1 α)
    {f : X → CotangentBundle I Q} (hf : ContMDiff IX (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ f)
    (hz : ∀ x v, mfderiv I IB ρ (f x).proj v = 0 → (f x).snd v + α.val (f x).proj ![v] = 0) :
    SmoothForm.mpullback (fibrationReductionMap I IB ρ ρc α ∘ f)
        (contMDiff_fibrationReductionMap_comp hρ hρc hf hz le_rfl)
        (SmoothTwoForm.prod (symplecticForm IB B) βc) =
      SmoothForm.mpullback f hf (symplecticForm I Q) := by
  have hπ : ContMDiff IX I ∞ fun x ↦ (f x).proj := (contMDiff_proj _).comp hf
  rw [SmoothTwoForm.prod_def, map_add, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_congr (f := Prod.fst ∘ fibrationReductionMap I IB ρ ρc α ∘ f) _
      (contMDiff_magneticReductionMap_comp hρ hf hz le_rfl) rfl,
    mpullback_magneticReductionMap_comp_symplecticForm hρ hf hz,
    SmoothForm.mpullback_congr (f := Prod.snd ∘ fibrationReductionMap I IB ρ ρc α ∘ f) _
      (hρc.comp hπ) rfl, ← SmoothForm.mpullback_mpullback _ _ hπ hρc, hβc]
  -- The second factor contributes `(π ∘ f)^* dα`, cancelling the magnetic correction.
  exact sub_add_cancel _ _

end Smooth

/-! ### Levels of the cotangent moment map -/

section MomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [CompleteSpace E] [IsManifold I ∞ Q]
  [MulAction G Q] [ContMDiffSMul IG I ∞ G Q] {α : SmoothForm I Q ℝ 1}
  {c : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-- **The image of the level is the fibre product.** Let the vertical tangent vectors of `ρ` be the
orbit directions, its differentials have continuous right inverses, `α` pair every fundamental
vector field with `-c`, `ρ_c` be surjective and `σ ∘ ρ_c = ρ`. The fibration reduction map carries
the level `μ⁻¹(c)` onto the fibre product `{(w, b) | π w = σ b}` of `T*B` and `B_c` over `B`. -/
theorem image_fibrationReductionMap_preimage_momentMap
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) (hρc : Surjective ρc)
    {σ : Bc → B} (hσ : ∀ q, σ (ρc q) = ρ q) :
    fibrationReductionMap I IB ρ ρc α '' (momentMap IG G ⁻¹' {c}) = {x | x.1.proj = σ x.2} := by
  refine Subset.antisymm ?_ fun ⟨w, b⟩ hwb ↦ ?_
  · rintro _ ⟨z, -, rfl⟩
    exact proj_fst_fibrationReductionMap hσ z
  -- Lift `b` to a point `q`, and `w` to a covector at `q` in the level.
  obtain ⟨q, rfl⟩ := hρc b
  obtain ⟨z, rfl, hz, hzw⟩ :=
    exists_proj_eq_and_momentMap_eq_and_magneticReductionMap_eq (hker q) (hρ q) hα
      (hwb.trans (hσ q))
  exact ⟨z, hz, Prod.ext hzw rfl⟩

variable [ContMDiffConstSMul I ∞ G Q]

/-- **The fibration reduction map is invariant under the stabilizer on the level.** Let `ρ` be
`G`-invariant, with differentials having continuous right inverses and vertical tangent vectors
the orbit directions, and let `α` pair every fundamental vector field with `-c`. Let `g` lie in the
coadjoint stabilizer `G_c` of `c`, let `ρ_c` be invariant under `g` and `α` invariant under `g⁻¹`.
For a covector `z` in `μ⁻¹(c)`, the images of `g • z` and `z` agree. -/
theorem fibrationReductionMap_smul
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hinv : ∀ (g : G) q, ρ (g • q) = ρ q) (hρd : ∀ q, MDifferentiableAt I IB ρ q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) {z : CotangentBundle I Q}
    (hz : momentMap IG G z = c) {g : G} (hρc : ∀ q, ρc (g • q) = ρc q)
    (hαg : SmoothForm.mpullback (fun x : Q ↦ g⁻¹ • x) (contMDiff_const_smul g⁻¹) α = α) :
    fibrationReductionMap I IB ρ ρc α (g • z) = fibrationReductionMap I IB ρ ρc α z := by
  refine Prod.ext ?_ ?_
  · rw [fst_fibrationReductionMap, fst_fibrationReductionMap,
      ← reductionMap_vectorBundleTranslateDiffeomorph α (g • z),
      ← reductionMap_vectorBundleTranslateDiffeomorph α z,
      vectorBundleTranslateDiffeomorph_smul_of_mpullback_inv_smul_eq hαg]
    exact reductionMap_smul hker hinv hρd hρ
      ((momentMap_vectorBundleTranslateDiffeomorph_eq_zero_iff hα z).2 hz) g
  · rw [snd_fibrationReductionMap, snd_fibrationReductionMap, proj_smul]
    exact hρc z.proj

/-- **The fibres of the fibration reduction map on the level are the stabilizer orbits.** Let `ρ`
have differentials with continuous right inverses, vertical tangent vectors the orbit directions
and fibres the `G`-orbits, let the fibres of `ρ_c` be the orbits of the coadjoint stabilizer `G_c`
of `c`, and let `α` be a `G_c`-invariant one-form pairing every fundamental vector field with `-c`.
Two covectors in `μ⁻¹(c)` have the same image under the fibration reduction map exactly when they
lie in one `G_c`-orbit. -/
theorem fibrationReductionMap_eq_fibrationReductionMap_iff
    (hker : ∀ q, (mfderiv I IB ρ q).ker = (InfinitesimalAction.fundamental IG G I Q).orbitTangent q)
    (hfib : ∀ q q', ρ q = ρ q' ↔ ∃ g : G, g • q = q') (hρd : ∀ q, MDifferentiableAt I IB ρ q)
    (hρ : ∀ q, (mfderiv I IB ρ q).HasRightInverse)
    (hfibc : ∀ q q', ρc q = ρc q' ↔
      ∃ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c, g • q = q')
    (hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
      SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) {z z' : CotangentBundle I Q}
    (hz : momentMap IG G z = c) (hz' : momentMap IG G z' = c) :
    fibrationReductionMap I IB ρ ρc α z = fibrationReductionMap I IB ρ ρc α z' ↔
      ∃ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c, g • z = z' := by
  have hinv : ∀ (g : G) q, ρ (g • q) = ρ q := fun g q ↦ ((hfib _ _).2 ⟨g, rfl⟩).symm
  -- The invariance of the map under an element `g` of the stabilizer.
  have hsmul {g : G} (hg : g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c) :=
    fibrationReductionMap_smul hker hinv hρd hρ hα hz (ρc := ρc)
      (fun q ↦ ((hfibc _ _).2 ⟨g, hg, rfl⟩).symm) (hαinv _ (inv_mem hg))
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, hgz⟩ ↦ hgz ▸ (hsmul hg).symm⟩
  obtain ⟨g, hg, hgq⟩ := (hfibc z.proj z'.proj).1 (congrArg Prod.snd h)
  refine ⟨g, hg, ?_⟩
  -- `g • z` and `z'` are covectors at the same point of the level with the same magnetic image.
  have hgz : momentMap IG G (g • z) = c := by
    rw [momentMap_smul, hz]
    exact Representation.mem_stabilizer.1 hg
  have hlevel {y : CotangentBundle I Q} (hy : momentMap IG G y = c) :=
    (momentMap_eq_iff_of_ker_eq (hker y.proj) hα).1 hy
  refine eq_of_magneticReductionMap_eq ((proj_smul g z).trans hgq) (hρ _) (hlevel hgz)
    (hlevel hz') ?_
  rw [← fst_fibrationReductionMap (ρc := ρc), hsmul hg, h, fst_fibrationReductionMap]

end MomentMap

end TauCeti.CotangentBundle

/-! ### The orbit projections of a free proper action -/

namespace ProperSMul

open TauCeti TauCeti.CotangentBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Q : Type*}
  [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [MulAction G Q]
  [ContMDiffSMul IG I ∞ G Q] [ProperSMul G Q] [IsCancelSMul G Q]
  {α : SmoothForm I Q ℝ 1} {c : Module.Dual ℝ (GroupLieAlgebra IG G)}

/-- **The fibration version of cotangent reduction: the image.** For a free proper action and a
one-form `α` pairing every fundamental vector field with `-c`, the fibration reduction map of the
orbit projections of `G` and of the coadjoint stabilizer `G_c` carries the level `μ⁻¹(c)` onto the
fibre product of `T*(Q ⧸ G)` and `Q ⧸ G_c` over `Q ⧸ G`, for any map `σ : Q ⧸ G_c → Q ⧸ G` with
`σ [q] = [q]`. -/
theorem image_fibrationReductionMap_preimage_momentMap_quotientMk
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ)
    {σ : MulAction.orbitRel.Quotient ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q →
      MulAction.orbitRel.Quotient G Q}
    (hσ : ∀ q, σ (Quotient.mk _ q) = Quotient.mk _ q) :
    letI := orbitRelQuotientChartedSpace IG G I Q
    fibrationReductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        α '' (momentMap IG G ⁻¹' {c}) =
      {x | x.1.proj = σ x.2} := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  exact CotangentBundle.image_fibrationReductionMap_preimage_momentMap ker_mfderiv_quotientMk
    (isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp)) hα Quotient.mk_surjective hσ

variable [ContMDiffConstSMul I ∞ G Q]

/-- **A stabilizer-invariant shift one-form exists at every value.** For a free proper action on a
σ-compact manifold `Q` and any value `c ∈ 𝔤*`, some one-form `α` on `Q` is invariant under the
coadjoint stabilizer `G_c` of `c` and pairs every fundamental vector field with `-c`. It is the
pairing `α = ⟨c, A_Q⟩` with a connection form `A` of the bundle of orbits, read on `Q`
(`ProperSMul.orbitConnectionForm`), which exists by
`TauCeti.PrincipalBundle.exists_isConnectionForm`. -/
theorem exists_mpullback_smul_eq_and_apply_fundamentalVectorField_eq_neg [SigmaCompactSpace Q]
    (c : Module.Dual ℝ (GroupLieAlgebra IG G)) :
    ∃ α : SmoothForm I Q ℝ 1,
      (∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
        SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α) ∧
      ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  let _ := orbitRelFiberBundle IG G I Q
  have := contMDiffFiberBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
  have := principalBundle_orbitRelFiber (I := IG) (G := G) (I' := I) (M := Q)
  -- The orbit space is Hausdorff and σ-compact, so the bundle of orbits has a connection form.
  have : SigmaCompactSpace (MulAction.orbitRel.Quotient G Q) :=
    isSigmaCompact_univ_iff.1 (Quotient.mk_surjective.range_eq ▸
      isSigmaCompact_range continuous_quotient_mk')
  obtain ⟨A, hA⟩ := PrincipalBundle.exists_isConnectionForm (B := MulAction.orbitRel.Quotient G Q)
    (G := G) (IB := 𝓘(ℝ, QuotientModelSpace EG E)) (IG := IG) (P := orbitRelFiber G Q)
  exact ⟨_, fun g hg ↦ mpullback_smul_mapCoeff_orbitConnectionForm hA
    (Representation.mem_stabilizer.1 hg),
    mapCoeff_orbitConnectionForm_apply_fundamentalVectorField hA c⟩

/-- **The fibration version of cotangent reduction: the fibres.** For a free proper action and a
one-form `α` invariant under the coadjoint stabilizer `G_c` of `c` and pairing every fundamental
vector field with `-c`, two covectors in the level `μ⁻¹(c)` have the same image under the
fibration reduction map of the orbit projections of `G` and of `G_c` exactly when they lie in one
`G_c`-orbit. -/
theorem fibrationReductionMap_eq_fibrationReductionMap_iff_quotientMk
    (hαinv : ∀ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c,
      SmoothForm.mpullback (fun x : Q ↦ g • x) (contMDiff_const_smul g) α = α)
    (hα : ∀ x ξ, α.val x ![fundamentalVectorField I ξ x] = -c ξ) {z z' : CotangentBundle I Q}
    (hz : momentMap IG G z = c) (hz' : momentMap IG G z' = c) :
    letI := orbitRelQuotientChartedSpace IG G I Q
    fibrationReductionMap I 𝓘(ℝ, QuotientModelSpace EG E) (Quotient.mk (MulAction.orbitRel G Q))
        (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
        α z =
        fibrationReductionMap I 𝓘(ℝ, QuotientModelSpace EG E)
          (Quotient.mk (MulAction.orbitRel G Q))
          (Quotient.mk (MulAction.orbitRel ((Lie.coadjointRepresentation ℝ IG G).stabilizer c) Q))
          α z' ↔
      ∃ g ∈ (Lie.coadjointRepresentation ℝ IG G).stabilizer c, g • z = z' := by
  let _ := orbitRelQuotientChartedSpace IG G I Q
  refine CotangentBundle.fibrationReductionMap_eq_fibrationReductionMap_iff ker_mfderiv_quotientMk
    (fun _ _ ↦ MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq)
    (fun q ↦ (contMDiff_quotientMk q).mdifferentiableAt (by simp))
    (isSubmersion_quotientMk.hasRightInverse_mfderiv (by simp)) (fun q q' ↦ ?_) hαinv hα hz hz'
  -- The orbits of the stabilizer, read as elements of `G`.
  rw [MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, g.property, hg⟩, fun ⟨g, hgc, hg⟩ ↦ ⟨⟨g, hgc⟩, hg⟩⟩

end ProperSMul
