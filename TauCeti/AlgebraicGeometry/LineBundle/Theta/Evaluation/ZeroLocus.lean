/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Cover
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Isomorphism
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates.Dense
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced

/-!
# Common zeros of sections with prescribed theta evaluation are stable under translation

Let `N` be a line bundle on `X` with theta coordinates `θ` of type `D` along complex points `φ z`
with dense image, and let `M` be a line bundle on `A'` with theta coordinates `θ'` of the same type
`D` along complex points `φ' z`, analytic in `z` and periodic under the lattice, that a closed map
`π : A' ⟶ X` maps to `φ z`; both for sections without common zero. Let `t b` be
sections of `N` whose theta evaluations are `γ * θ'_b`. Given a morphism `ν` of `A'` that acts on
the points as multiplication by `n`, a translation `T` of `A'` by `z₀` with `n • z₀` in the
lattice, lying over a morphism `g` of `X`, and an isomorphism
`ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m` with `0 < m`, the preimage under `g` of the common zero
locus of the sections `t b` contains that locus.

If moreover `X` lies over a valuation ring `O` with fraction field `ℂ`, the type `D` is positive,
`n` is a unit of `O` that carries the dual lattice into the lattice, and for every `a` in the dual
lattice there are a translation `T a` of `A'` by `a` lying over a morphism `g a` of `X` and a lift
`Λ a` of `g a` to `N` with `Λ a ∘ Λ (-a)` a unit multiple of the identity, then the cover lemma
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`
gives such sections `t b` for some `γ ≠ 0`, and by the stability under every `g a` they have no
common zero. The cover lemma needs `φ` analytic and periodic, and `g a` acting on `φ` as the
translation by `a`; all three follow from the same properties of `φ'` through `π`.

The proof runs on the reduced closure `Γ` of the points `φ' z` in `A'`. The sections
`X_{ib} = w (ν^* π^* s_i ⊗ s'_b ^ m)` and `Y_{jb} = ν^* s'_j ⊗ (π^* t_b) ^ m` of
`Q = ν^* M ⊗ (π^* N) ^ m` on `A'` are such that `X_{ib} ⊗ T^* Y_{jb'}` and `Y_{jb} ⊗ T^* X_{ib'}`
have the same nonvanishing locus after pullback to `Γ`, as their theta evaluations agree; at a point
of `Γ` over a common zero `x` of the `t b`, the sections `Y_{jb}` vanish, so the `T^* Y_{jb'}`
vanish too, that is the `t b'` vanish at `g x`.

## Main results

* `TauCeti.AlgebraicGeometry.preimage_iSup_le_of_preimage_inf_le`: for `p : Γ ⟶ A'` and
  `π : A' ⟶ X` with `p ≫ π` surjective, inclusions between preimages under `p` of certain opens of
  `A'` show that a union of opens of `X` contains its preimage under a morphism `g` of `X`; this is
  the topological step of the next result.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`: the union of
  the loci where the `t b` do not vanish contains its preimage under `g`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_thetaEval_eq_mul_iSup_eq_top`: sections
  `t b` of `N` without common zero and with theta evaluations `γ * θ'_b`, `γ ≠ 0`.

## References

* Adapted from the proof of `New.Variety.exists_section_of_hasThetaCoords` in
  `src/Lib/Shimura/ArcExtension.lean` of https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6` (Apache 2.0), the step that excludes common zeros of the sections `r j`
  on the closure `Γ`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace TauCeti.AlgebraicGeometry

variable {ι κ : Type*}

/-- **The topological step.** Let `p : Γ ⟶ A'`, `π : A' ⟶ X` with `p ≫ π` surjective, and
`ν`, `T` morphisms of `A'` with `T ≫ π = π ≫ g`. Let the opens `S i` cover `X` and the opens
`S' b` cover `A'`, and let `X_{ib} = ν⁻¹ π⁻¹ S i ⊓ S' b` and `Y_{jb} = ν⁻¹ S' j ⊓ π⁻¹ W b`, opens
of `A'`. If `p⁻¹ X_{ib} ⊓ (p ≫ T)⁻¹ Y_{jb'} ≤ p⁻¹ π⁻¹ W b` on `Γ`, then the union of the `W b`
contains its preimage under `g`: a point of `Γ` over a point outside the union lies in some
`p⁻¹ X_{ib}`, so in no `(p ≫ T)⁻¹ Y_{jb'}`. -/
theorem preimage_iSup_le_of_preimage_inf_le {Γ A' X : Scheme.{u}} (p : Γ ⟶ A')
    (π : A' ⟶ X) (ν T : A' ⟶ A') (g : X ⟶ X) (hTπ : T ≫ π = π ≫ g)
    (hsurj : Function.Surjective (p ≫ π))
    {S : ι → X.Opens} (hS : ⨆ i, S i = ⊤) {S' : κ → A'.Opens} (hS' : ⨆ b, S' b = ⊤)
    {W : κ → X.Opens}
    (key : ∀ i b j b', p ⁻¹ᵁ (ν ⁻¹ᵁ π ⁻¹ᵁ S i ⊓ S' b) ⊓ (p ≫ T) ⁻¹ᵁ (ν ⁻¹ᵁ S' j ⊓ π ⁻¹ᵁ W b') ≤
      p ⁻¹ᵁ π ⁻¹ᵁ W b) :
    g ⁻¹ᵁ (⨆ b, W b) ≤ ⨆ b, W b := by
  intro x hx
  by_contra hxW
  obtain ⟨ζ, rfl⟩ := hsurj x
  have hgx : π (T (p ζ)) ∈ ⨆ b, W b := by
    rw [← Scheme.Hom.comp_apply, hTπ, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply p π]
    exact hx
  obtain ⟨b', hb'⟩ := TopologicalSpace.Opens.mem_iSup.1 hgx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hS.symm ▸ TopologicalSpace.Opens.mem_top (π (ν (p ζ))) : π (ν (p ζ)) ∈ ⨆ i, _)
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hS'.symm ▸ TopologicalSpace.Opens.mem_top (p ζ) : p ζ ∈ ⨆ b, _)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
    (hS'.symm ▸ TopologicalSpace.Opens.mem_top (ν (T (p ζ))) : ν (T (p ζ)) ∈ ⨆ b, _)
  have hζ : ζ ∈ p ⁻¹ᵁ (ν ⁻¹ᵁ π ⁻¹ᵁ S i ⊓ S' b) ⊓ (p ≫ T) ⁻¹ᵁ (ν ⁻¹ᵁ S' j ⊓ π ⁻¹ᵁ W b') :=
    ⟨⟨hi, hb⟩, hj, hb'⟩
  exact hxW (TopologicalSpace.Opens.mem_iSup.2 ⟨b, key i b j b' hζ⟩)

namespace HasThetaCoordinates

open SchemePointTopology

variable {X A' : Scheme.{0}} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {k : Type} [CommRing k] [Algebra k ℂ] {f' : A' ⟶ Spec (.of k)} {φ' : V → Points (R := ℂ) f'}
  {φ : V → (Spec (.of ℂ) ⟶ X)} {N : X.Modules} {M : A'.Modules}
  [SheafOfModules.isInvertible X N] [SheafOfModules.isInvertible A' M]
  {s : ι → Γ(N, ⊤)} {s' : κ → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {θ' : V → κ → ℂ}

/-- **Evaluations on `ν^* M ⊗ (π^* N) ^ m`.** In the setting of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`, there are
homogeneous coordinates `ev z` of the points `φ' z` for all sections of `Q = ν^* M ⊗ (π^* N) ^ m`
and a constant `c` such that `X_{ib} = w (ν^* π^* s_i ⊗ s'_b ^ m)` evaluates to
`c * θ_i (n • z) * θ'_b (z) ^ m` and `Y_{jb} = ν^* s'_j ⊗ (π^* t_b) ^ m` to
`θ'_j (n • z) * (γ * θ'_b z) ^ m`. -/
private theorem exists_eval_tmulRight_of_iso (hφ' : ∀ z, IsAnalyticFamilyAt φ' z)
    (hL : ∀ (l : L) (z : V), φ' (z + l) = φ' z) (π : A' ⟶ X) (hπ : ∀ z, (φ' z).val ≫ π = φ z)
    (h : HasThetaCoordinates N s φ D θ) (hs : ⨆ i, N.nonvanishingLocus (s i) = ⊤)
    (h' : HasThetaCoordinates M s' (fun z ↦ (φ' z).val) D θ')
    (hs' : ⨆ b, M.nonvanishingLocus (s' b) = ⊤)
    {t : κ → Γ(N, ⊤)} {γ : ℂ} (ht : ∀ b z, h.thetaEval (t b) z = γ * θ' z b)
    {n : ℕ} (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val)
    {N' Nν Mν : A'.Modules}
    {Φπ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M Mν Φ₂)
    {m : ℕ} (w : Nν ⊗ TauCeti.tensorPow M m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    ∃ (ev : V → Γ(Mν ⊗ TauCeti.tensorPow N' m, ⊤) → ℂ) (c : ℂ),
      (∀ z, (φ' z).val.IsHomogeneousCoordinates (Mν ⊗ TauCeti.tensorPow N' m) id
        fun u ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (ev z u)) ∧
      (∀ i b z, ev z (w.hom.app ⊤ (Scheme.Modules.tmulRight Nν
        (Scheme.Modules.tensorPowSection (s' b) m) (Φ₁ (Φπ (s i))))) =
          c * (θ (n • z) i * θ' z b ^ m)) ∧
      ∀ j b z, ev z (Scheme.Modules.tmulRight Mν
        (Scheme.Modules.tensorPowSection (Φπ (t b)) m) (Φ₂ (s' j))) =
          θ' (n • z) j * (γ * θ' z b) ^ m := by
  have := hΦπ.isInvertible
  have := hΦ₂.isInvertible
  have hθ := h.exists_ne_zero hs
  have hθ' := h'.exists_ne_zero hs'
  -- multiplication by `n` on `V`
  let A : V →L[ℂ] V := (n : ℂ) • ContinuousLinearMap.id ℂ V
  have hAz (z : V) : A z = n • z := by simp [A, Nat.cast_smul_eq_nsmul]
  have hAL : Set.MapsTo A L L := fun l hl ↦ by
    rw [SetLike.mem_coe, hAz]
    exact nsmul_mem hl n
  have hν' (z : V) : (φ' z).val ≫ ν = (φ' (A z)).val := by rw [hAz, hν]
  -- theta coordinates of `π^* N` for the sections `s i` and `t b`, and their pull-backs
  have hmem (j : ι ⊕ κ) : h.thetaEval (Sum.elim s t j) ∈ D.thetaSpace := by
    rcases j with i | b
    · simpa [funext (h.thetaEval_section i)] using h.mem_thetaSpace i
    · have : h.thetaEval (t b) = γ • fun z ↦ θ' z b := funext (ht b)
      simpa [this] using Submodule.smul_mem _ γ (h'.mem_thetaSpace b)
  have hst0 := h.hasThetaCoordinates_thetaEval hmem
  have hst : HasThetaCoordinates N (Sum.elim s t) (fun z ↦ (φ' z).val ≫ π) D
      fun z j ↦ h.thetaEval (Sum.elim s t j) z :=
    ⟨hst0.mem_thetaSpace, fun z ↦ by simpa only [hπ] using hst0.isHomogeneousCoordinates z⟩
  have hN' := hst.comp_isSectionLift hΦπ
  have hP := ((hN'.comp_sections Sum.inl).pullback_of_isSectionLift hΦ₁ A hAL hν').tensorObj
    (h'.tensorPow m)
  have hQ := (h'.pullback_of_isSectionLift hΦ₂ A hAL hν').tensorObj (hN'.tensorPow m)
  -- the isomorphism `w` multiplies theta evaluations by a constant
  obtain ⟨c, -, hc⟩ := exists_ne_zero_thetaEval_hom_app_eq hφ' hL w hQ
    (fun z ↦ by
      obtain ⟨j, hj⟩ := hθ' (A z)
      obtain ⟨i, hi⟩ := hθ z
      exact ⟨(j, .inl i), mul_ne_zero hj (pow_ne_zero _ (by simpa using hi))⟩)
    hP (fun z ↦ by
      obtain ⟨i, hi⟩ := hθ (A z)
      obtain ⟨b, hb⟩ := hθ' z
      exact ⟨(i, b), mul_ne_zero (by simpa using hi) (pow_ne_zero _ hb)⟩)
  simp only [sub_self, zero_div, Complex.exp_zero, mul_one] at hc
  refine ⟨fun z u ↦ hQ.thetaEval u z, c, fun z ↦ hQ.isHomogeneousCoordinates_thetaEval z id,
    fun i b z ↦ ?_, fun j b z ↦ ?_⟩
  · dsimp only
    rw [hc, ← hAz]
    refine (congrArg (c * ·) (hP.thetaEval_section (i, b) z)).trans ?_
    simp
  · dsimp only
    rw [← hAz]
    simpa [ht] using hQ.thetaEval_section (j, .inr b) z

/-- **Common zeros of sections with theta evaluation `γ * θ'` are stable under translation.** See
the module docstring for the setting: `θ` and `θ'` are theta coordinates of the same type `D` for
sections `s i` of `N` on `X` and `s' b` of `M` on `A'`, without common zeros, along points `φ z`
and `φ' z` with `φ' z ≫ π = φ z`; the sections `t b` of `N` have theta evaluation `γ * θ'_b`;
`ν` maps `φ' z` to `φ' (n • z)` and `T` maps `φ' z` to `φ' (z + z₀)`, with `n • z₀ ∈ L` and
`T ≫ π = π ≫ g`; `Φπ`, `Φ₁`, `Φ₂` are lifts of `π`, `ν`, `ν`; and `w` is an isomorphism
`ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m`. If `π` is a closed map and the points `φ z` are
dense, then the locus where some `t b` does not vanish contains its preimage under `g`. -/
theorem preimage_iSup_nonvanishingLocus_le (hφ' : ∀ z, IsAnalyticFamilyAt φ' z)
    (hL : ∀ (l : L) (z : V), φ' (z + l) = φ' z)
    (hd : Dense (Set.range fun z ↦ φ z (IsLocalRing.closedPoint ℂ)))
    (π : A' ⟶ X) (hπc : IsClosedMap π) (hπ : ∀ z, (φ' z).val ≫ π = φ z)
    (h : HasThetaCoordinates N s φ D θ) (hs : ⨆ i, N.nonvanishingLocus (s i) = ⊤)
    (h' : HasThetaCoordinates M s' (fun z ↦ (φ' z).val) D θ')
    (hs' : ⨆ b, M.nonvanishingLocus (s' b) = ⊤)
    {t : κ → Γ(N, ⊤)} {γ : ℂ} (ht : ∀ b z, h.thetaEval (t b) z = γ * θ' z b)
    {n : ℕ} (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val)
    {z₀ : V} (hz₀ : n • z₀ ∈ L) (T : A' ⟶ A') (hT : ∀ z, (φ' z).val ≫ T = (φ' (z + z₀)).val)
    (g : X ⟶ X) (hTπ : T ≫ π = π ≫ g)
    {N' Nν Mν : A'.Modules}
    {Φπ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M Mν Φ₂)
    {m : ℕ} (hm : 0 < m) (w : Nν ⊗ TauCeti.tensorPow M m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    g ⁻¹ᵁ (⨆ b, N.nonvanishingLocus (t b)) ≤ ⨆ b, N.nonvanishingLocus (t b) := by
  have := hΦπ.isInvertible
  have := hΦ₁.isInvertible
  have := hΦ₂.isInvertible
  -- the reduced closure `Γ` of the points `φ' z`, which `p ≫ π` maps onto `X`: its image is
  -- closed, as `p` is a closed immersion and `π` a closed map, and contains the dense `φ z`
  obtain ⟨Γ, p, e', hp, -, hpe, hdense⟩ :=
    Scheme.exists_reduced_closure_of_family fun z ↦ (φ' z).val
  have hφp (z : V) (x : Spec (.of ℂ)) : (p ≫ π) (e' z x) = φ z x := by
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, hpe, hπ]
  have hsurj : Function.Surjective (p ≫ π) := by
    have hcl : IsClosed (Set.range (p ≫ π)) := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      exact hπc _ (p.isClosedEmbedding.isClosed_range)
    have hsub : Set.range (fun z ↦ φ z (IsLocalRing.closedPoint ℂ)) ⊆ Set.range (p ≫ π) :=
      Set.range_subset_iff.2 fun z ↦ ⟨_, hφp z _⟩
    exact Set.range_eq_univ.1 (hcl.closure_eq.symm.trans (hd.mono hsub).closure_eq)
  obtain ⟨ev, c, hev, hX, hY⟩ :=
    exists_eval_tmulRight_of_iso hφ' hL π hπ h hs h' hs' ht ν hν hΦπ hΦ₁ hΦ₂ w
  refine preimage_iSup_le_of_preimage_inf_le p π ν T g hTπ hsurj hs hs'
    fun i b j b' ↦ ?_
  -- the identity of products of evaluations, from `n • z₀ ∈ L`, on the loci of `X i b`, `Y j b`
  have key := Scheme.Modules.preimage_inf_preimage_nonvanishingLocus_eq hdense p (p ≫ T)
    (ev₁ := fun z u ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (ev z u))
    (ev₂ := fun z u ↦ (Scheme.ΓSpecIso (.of ℂ)).inv (ev (z + z₀) u))
    (fun z ↦ hpe z ▸ hev z) (fun z ↦ by rw [← Category.assoc, hpe, hT]; exact hev (z + z₀))
    (x := w.hom.app ⊤ (Scheme.Modules.tmulRight Nν
      (Scheme.Modules.tensorPowSection (s' b) m) (Φ₁ (Φπ (s i)))))
    (y := Scheme.Modules.tmulRight Mν (Scheme.Modules.tensorPowSection (Φπ (t b')) m) (Φ₂ (s' j)))
    (x' := Scheme.Modules.tmulRight Mν (Scheme.Modules.tensorPowSection (Φπ (t b)) m) (Φ₂ (s' j)))
    (y' := w.hom.app ⊤ (Scheme.Modules.tmulRight Nν
      (Scheme.Modules.tensorPowSection (s' b') m) (Φ₁ (Φπ (s i))))) fun z ↦ by
      simp only [← map_mul]
      congr 1
      have hn : n • (z + z₀) = n • z + ((⟨n • z₀, hz₀⟩ : L) : V) := smul_add n z z₀
      rw [hX, hY, hY, hX, hn, h.apply_add, h'.apply_add]
      ring
  simp only [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tmulRight,
    Scheme.Modules.nonvanishingLocus_tensorPowSection _ hm, hΦ₁.nonvanishingLocus_apply,
    hΦ₂.nonvanishingLocus_apply, hΦπ.nonvanishingLocus_apply] at key
  exact fun _ hζ ↦ (key.le hζ).1.2

/-- **Sections without common zero with prescribed theta evaluations.** Let `X` be a scheme over a
valuation ring `O` with fraction field `ℂ`, and let `N` have theta coordinates `θ` of positive type
`D` along complex points `φ z` of `X` with dense image, for sections `s i` without common zero. Let
`n` be a unit of `O` with `n • a ∈ L` for all `a` in the dual lattice, and let there be, for these
`a`, lifts `Λ a` to `N` of morphisms `g a` of `X` as in
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_iSup_nonvanishingLocus_le`.
Let `θ'` be theta coordinates of the same type `D` for sections `s' b` of `M` on `A'` without common
zero, along an analytic family of points `φ' z`, periodic under `L`, over the `φ z`, with the data
of `TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le` for the
translations `T a` over `g a` by all `a` in the dual lattice. Analyticity and periodicity of `φ`,
and the action of `g a` on `φ`, follow from these. Then for some `γ ≠ 0` there are sections `t b`
of `N` without common zero whose theta evaluations are `γ * θ'_b`. -/
theorem exists_thetaEval_eq_mul_iSup_eq_top {O : Type} [CommRing O] [IsDomain O] [ValuationRing O]
    [Algebra O ℂ] [IsFractionRing O ℂ] [X.Over (Spec (.of O))] [Finite ι] [Finite κ]
    {φ : V → Points (R := ℂ) (X ↘ Spec (.of O))}
    (h : HasThetaCoordinates N s (fun z ↦ (φ z).val) D θ)
    (hs : ⨆ i, N.nonvanishingLocus (s i) = ⊤)
    (hd : Dense (Set.range fun z ↦ (φ z).val (IsLocalRing.closedPoint ℂ)))
    (hD : D.IsPositive) {n : ℕ} (hn : IsUnit (n : O))
    (hnL : ∀ a ∈ D.riemannForm.dualSubmodule L, n • a ∈ L)
    {g : V → (X ⟶ X)} {Λ : V → Γ(N, ⊤) → Γ(N, ⊤)}
    (hΛ : ∀ a ∈ D.riemannForm.dualSubmodule L, (g a).IsSectionLift N N (Λ a))
    (hu : ∀ a ∈ D.riemannForm.dualSubmodule L, ∃ u : O, ∀ t, u • Λ a (Λ (-a) t) = t)
    (π : A' ⟶ X) (hπc : IsClosedMap π) (hπ : ∀ z, (φ' z).val ≫ π = (φ z).val)
    (hφ' : ∀ z, IsAnalyticFamilyAt φ' z) (hL' : ∀ (l : L) (z : V), φ' (z + l) = φ' z)
    (h' : HasThetaCoordinates M s' (fun z ↦ (φ' z).val) D θ')
    (hs' : ⨆ b, M.nonvanishingLocus (s' b) = ⊤)
    (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val) {T : V → (A' ⟶ A')}
    (hT : ∀ a ∈ D.riemannForm.dualSubmodule L, ∀ z, (φ' z).val ≫ T a = (φ' (z + a)).val)
    (hTπ : ∀ a ∈ D.riemannForm.dualSubmodule L, T a ≫ π = π ≫ g a) {N' Nν Mν : A'.Modules}
    {Φπ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M Mν Φ₂)
    {m : ℕ} (hm : 0 < m) (w : Nν ⊗ TauCeti.tensorPow M m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    ∃ (γ : ℂ) (t : κ → Γ(N, ⊤)), γ ≠ 0 ∧ (∀ b z, h.thetaEval (t b) z = γ * θ' z b) ∧
      ⨆ b, N.nonvanishingLocus (t b) = ⊤ := by
  -- analyticity and periodicity of `φ`, and the action of the `g a` on it, come from `φ'`
  have hφ (z : V) : IsAnalyticFamilyAt φ z := isAnalyticFamilyAt_iff.2 fun U hU u ↦ by
    simp only [← hπ, Scheme.Hom.sectionValue_comp] at hU ⊢
    exact isAnalyticFamilyAt_iff.1 (hφ' z) (π ⁻¹ᵁ U) hU (π.app U u)
  have hL (l : L) (z : V) : φ (z + l) = φ z := Subtype.ext <| by rw [← hπ, hL', hπ]
  have hg (a : V) (ha : a ∈ D.riemannForm.dualSubmodule L) (z : V) :
      (φ z).val ≫ g a = (φ (z + a)).val := by
    rw [← hπ, Category.assoc, ← hTπ a ha, ← Category.assoc, hT a ha, hπ]
  obtain ⟨b₀, hb₀⟩ := h'.exists_ne_zero hs' 0
  obtain ⟨γ, hγ, hex, hW⟩ := exists_ne_zero_forall_iSup_nonvanishingLocus_le hφ hL h
    (h.exists_ne_zero hs) hd hD hn hnL hΛ hg hu (f := fun b z ↦ θ' z b) h'.mem_thetaSpace
    ⟨b₀, fun h0 ↦ hb₀ (congrFun h0 0)⟩
  choose t ht using hex
  have ht' (b : κ) (z : V) : h.thetaEval (t b) z = γ * θ' z b := congrFun (ht b) z
  -- the union of the nonvanishing loci of the `t b` contains its preimages under the `g a`
  exact ⟨γ, t, hγ, ht', top_unique <| hs.ge.trans <|
    hW t ht _ (le_iSup fun b ↦ N.nonvanishingLocus (t b)) fun a ha ↦
      preimage_iSup_nonvanishingLocus_le hφ' hL' hd π hπc hπ h hs h' hs' ht' ν hν (hnL a ha) (T a)
        (hT a ha) (g a) (hTπ a ha) hΦπ hΦ₁ hΦ₂ hm w⟩

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
