/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Evaluation.Isomorphism
public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates.Dense
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Common zeros of sections with prescribed theta evaluation are stable under translation

Let `N` be a line bundle on `X` with theta coordinates `θ` of type `D` along complex points `φ z`,
and let `M` be a line bundle on `A'` with theta coordinates `θ'` of the same type `D` along
complex points `φ' z` that a morphism `π : A' ⟶ X` maps to `φ z`. Let `t b` be sections of `N`
whose theta evaluations are `γ * θ'_b`. Given a morphism `ν` of `A'` that acts on the points as
multiplication by `n`, a translation `T` of `A'` by `z₀` with `n • z₀` in the lattice, lying over
a morphism `g` of `X`, and an isomorphism `ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m`, the common
zero locus of the sections `t b` is stable under `g`.

The proof runs on the reduced closure `Γ` of the points `φ' z`. There the sections
`X_{ib} = w (ν^* π^* s_i ⊗ s'_b ^ m)` and `Y_{jb} = ν^* s'_j ⊗ (π^* t_b) ^ m` of
`Q = ν^* M ⊗ (π^* N) ^ m` satisfy `X_{ib} ⊗ T^* Y_{jb'} = T^* X_{ib'} ⊗ Y_{jb}` up to the
nonvanishing loci, as their theta evaluations agree; at a point of `Γ` over a common zero `x` of the
`t b`, the sections `Y_{jb}` vanish, so the `T^* Y_{jb'}` vanish too, that is the `t b'` vanish at
`g x`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.surjective_of_dense_subset_range`: a universally closed morphism
  whose image contains a dense set is surjective.
* `TauCeti.AlgebraicGeometry.iSup_preimage_le_of_preimage_inf_eq`: the topological step, from the
  identities between the loci of the `X_{ib}` and `Y_{jb}` on `Γ` to the stability of the common
  zero locus.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_eval_tmulRight_of_iso`: evaluations of the
  sections of `Q` at the points `φ' z`, with their values on `X_{ib}` and `Y_{jb}`.
* `TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`: the union of
  the loci where the `t b` do not vanish contains its preimage under `g`.

## References

* Adapted from the proof of `New.Variety.exists_section_of_hasThetaCoords` in
  `src/Lib/Shimura/ArcExtension.lean` of https://github.com/leanprover-community/riemann-hypothesis
  at commit `bc0e48a9c6` (Apache 2.0), the step that excludes common zeros of the sections `r j`
  on the closure `Γ`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory

/-- A universally closed morphism whose image contains a dense set is surjective: its image is
closed. -/
theorem AlgebraicGeometry.Scheme.Hom.surjective_of_dense_subset_range {Y X : Scheme.{u}}
    (f : Y ⟶ X) [UniversallyClosed f] {S : Set X} (hS : Dense S) (h : S ⊆ Set.range f) :
    Function.Surjective f := fun x ↦
  closure_minimal h f.isClosedMap.isClosed_range (hS.closure_eq ▸ Set.mem_univ x)

namespace TauCeti.AlgebraicGeometry

variable {ι κ : Type*}

/-- **The topological step.** Let `p : Γ ⟶ A'`, `π : A' ⟶ X` with `p ≫ π` surjective, and
`ν`, `T` morphisms of `A'` with `T ≫ π = π ≫ g`. Let the opens `S i` cover `X` and the opens
`S' b` cover `A'`. If on `Γ` the loci `X_{ib} = p⁻¹ (ν⁻¹ π⁻¹ S i ⊓ S' b)` and
`Y_{jb} = p⁻¹ (ν⁻¹ S' j ⊓ π⁻¹ W b)` satisfy `X_{ib} ⊓ T⁻¹ Y_{jb'} = Y_{jb} ⊓ T⁻¹ X_{ib'}`, then
the union of the `W b` contains its preimage under `g`: over a point outside it every `Y_{jb}`
vanishes, so every `T⁻¹ Y_{jb'}` does. -/
theorem iSup_preimage_le_of_preimage_inf_eq {Γ A' X : Scheme.{u}} (p : Γ ⟶ A') (π : A' ⟶ X)
    (ν T : A' ⟶ A') (g : X ⟶ X) (hTπ : T ≫ π = π ≫ g) (hsurj : Function.Surjective (p ≫ π))
    {S : ι → X.Opens} (hS : ⨆ i, S i = ⊤) {S' : κ → A'.Opens} (hS' : ⨆ b, S' b = ⊤)
    {W : κ → X.Opens}
    (key : ∀ i b j b', p ⁻¹ᵁ (ν ⁻¹ᵁ π ⁻¹ᵁ S i ⊓ S' b) ⊓ (p ≫ T) ⁻¹ᵁ (ν ⁻¹ᵁ S' j ⊓ π ⁻¹ᵁ W b') =
      p ⁻¹ᵁ (ν ⁻¹ᵁ S' j ⊓ π ⁻¹ᵁ W b) ⊓ (p ≫ T) ⁻¹ᵁ (ν ⁻¹ᵁ π ⁻¹ᵁ S i ⊓ S' b')) :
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
  rw [key] at hζ
  exact hxW (TopologicalSpace.Opens.mem_iSup.2 ⟨b, hζ.1.2⟩)

namespace HasThetaCoordinates

open SchemePointTopology

variable {X A' : Scheme.{0}} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  {k : Type} [CommRing k] [Algebra k ℂ] {f' : A' ⟶ Spec (.of k)} {φ' : V → Points (R := ℂ) f'}
  {φ : V → (Spec (.of ℂ) ⟶ X)} {N : X.Modules} {M : A'.Modules}
  [SheafOfModules.isInvertible X N] [SheafOfModules.isInvertible A' M]
  {s : ι → Γ(N, ⊤)} {s' : κ → Γ(M, ⊤)} {D : AppellHumbertData L} {θ : V → ι → ℂ}
  {θ' : V → κ → ℂ}

omit [SheafOfModules.isInvertible X N] [SheafOfModules.isInvertible A' M] in
/-- **Evaluations on `ν^* M ⊗ (π^* N) ^ m`.** In the setting of
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.preimage_iSup_nonvanishingLocus_le`, there are
homogeneous coordinates `ev z` of the points `φ' z` for all sections of `Q = ν^* M ⊗ (π^* N) ^ m`
and a constant `c` such that `X_{ib} = w (ν^* π^* s_i ⊗ s'_b ^ m)` evaluates to
`c * θ_i (n • z) * θ'_b (z) ^ m` and `Y_{jb} = ν^* s'_j ⊗ (π^* t_b) ^ m` to
`θ'_j (n • z) * (γ * θ'_b z) ^ m`. -/
theorem exists_eval_tmulRight_of_iso (hφ' : ∀ z, IsAnalyticFamilyAt φ' z)
    (hL : ∀ (l : L) (z : V), φ' (z + l) = φ' z) (π : A' ⟶ X) (hπ : ∀ z, (φ' z).val ≫ π = φ z)
    (h : HasThetaCoordinates N s φ D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (h' : HasThetaCoordinates M s' (fun z ↦ (φ' z).val) D θ') (hθ' : ∀ z, ∃ b, θ' z b ≠ 0)
    {t : κ → Γ(N, ⊤)} {γ : ℂ} (ht : ∀ b z, h.thetaEval (t b) z = γ * θ' z b)
    {n : ℕ} (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val)
    {N' Nν Mν : A'.Modules} [SheafOfModules.isInvertible A' N']
    [SheafOfModules.isInvertible A' Mν]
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
`ν^* π^* N ⊗ M ^ m ≅ ν^* M ⊗ (π^* N) ^ m`. If `π` is universally closed and the points `φ z` are
dense, then the locus where some `t b` does not vanish contains its preimage under `g`. -/
theorem preimage_iSup_nonvanishingLocus_le (hφ' : ∀ z, IsAnalyticFamilyAt φ' z)
    (hL : ∀ (l : L) (z : V), φ' (z + l) = φ' z)
    (hd : Dense (Set.range fun z ↦ φ z (IsLocalRing.closedPoint ℂ)))
    (π : A' ⟶ X) [UniversallyClosed π] (hπ : ∀ z, (φ' z).val ≫ π = φ z)
    (h : HasThetaCoordinates N s φ D θ) (hθ : ∀ z, ∃ i, θ z i ≠ 0)
    (hs : ⨆ i, N.nonvanishingLocus (s i) = ⊤)
    (h' : HasThetaCoordinates M s' (fun z ↦ (φ' z).val) D θ') (hθ' : ∀ z, ∃ b, θ' z b ≠ 0)
    (hs' : ⨆ b, M.nonvanishingLocus (s' b) = ⊤)
    {t : κ → Γ(N, ⊤)} {γ : ℂ} (ht : ∀ b z, h.thetaEval (t b) z = γ * θ' z b)
    {n : ℕ} (ν : A' ⟶ A') (hν : ∀ z, (φ' z).val ≫ ν = (φ' (n • z)).val)
    {z₀ : V} (hz₀ : n • z₀ ∈ L) (T : A' ⟶ A') (hT : ∀ z, (φ' z).val ≫ T = (φ' (z + z₀)).val)
    (g : X ⟶ X) (hTπ : T ≫ π = π ≫ g)
    {N' Nν Mν : A'.Modules} [SheafOfModules.isInvertible A' N']
    [SheafOfModules.isInvertible A' Nν] [SheafOfModules.isInvertible A' Mν]
    {Φπ : Γ(N, ⊤) → Γ(N', ⊤)} (hΦπ : π.IsSectionLift N N' Φπ)
    {Φ₁ : Γ(N', ⊤) → Γ(Nν, ⊤)} (hΦ₁ : ν.IsSectionLift N' Nν Φ₁)
    {Φ₂ : Γ(M, ⊤) → Γ(Mν, ⊤)} (hΦ₂ : ν.IsSectionLift M Mν Φ₂)
    {m : ℕ} (hm : 0 < m) (w : Nν ⊗ TauCeti.tensorPow M m ≅ Mν ⊗ TauCeti.tensorPow N' m) :
    g ⁻¹ᵁ (⨆ b, N.nonvanishingLocus (t b)) ≤ ⨆ b, N.nonvanishingLocus (t b) := by
  -- the reduced closure `Γ` of the points `φ' z`, which `p ≫ π` maps onto `X`
  obtain ⟨Γ, p, e', hp, -, hpe, hdense⟩ :=
    Scheme.exists_reduced_closure_of_family fun z ↦ (φ' z).val
  have hsurj := (p ≫ π).surjective_of_dense_subset_range hd (by
    rintro _ ⟨z, rfl⟩
    refine ⟨(e' z : Spec (.of ℂ) ⟶ Γ) (IsLocalRing.closedPoint ℂ), ?_⟩
    change (p ≫ π) _ = φ z _
    rw [← hπ z, ← hpe z]
    rfl)
  obtain ⟨ev, c, hev, hX, hY⟩ :=
    exists_eval_tmulRight_of_iso hφ' hL π hπ h hθ h' hθ' ht ν hν hΦπ hΦ₁ hΦ₂ w
  refine iSup_preimage_le_of_preimage_inf_eq p π ν T g hTπ hsurj hs hs' fun i b j b' ↦ ?_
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
  simpa only [Scheme.Modules.nonvanishingLocus_hom_app, Scheme.Modules.nonvanishingLocus_tmulRight,
    Scheme.Modules.nonvanishingLocus_tensorPowSection _ hm, hΦ₁.nonvanishingLocus_apply,
    hΦ₂.nonvanishingLocus_apply, hΦπ.nonvanishingLocus_apply] using key

end TauCeti.AlgebraicGeometry.HasThetaCoordinates
