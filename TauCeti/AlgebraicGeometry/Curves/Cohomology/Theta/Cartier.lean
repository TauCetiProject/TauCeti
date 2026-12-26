/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Cohomology.Theta.Locus
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.TwoTermModel
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.FittingIdeal
import TauCeti.Algebra.Homology.EulerCharacteristic.Fiber
import TauCeti.Algebra.Homology.ModuleCat.FreeLocalization
import TauCeti.Algebra.Homology.ModuleCat.TwoTerm
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The theta locus as an effective Cartier divisor

For a proper flat family over a Noetherian integral affine base covered by two affine
opens, the theta locus of a line bundle is effective Cartier if one residue fibre is
acyclic. This applies to affine base changes of a smooth proper connected curve.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.Modules Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {R : Type u} [CommRing R]

private theorem exists_fittingIdeal_span_singleton_of_free_baseChange
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsStrictlyLE 1]
    [Module.Finite R (P.X 0)] [Module.Finite R (P.X 1)]
    (hr : Module.finrank R (P.X 0) = Module.finrank R (P.X 1))
    {S : Type u} [CommRing S] [IsDomain S] [Algebra R S]
    (hinj : Function.Injective (algebraMap R S))
    (hfree₀ : Module.Free S (S ⊗[R] P.X 0)) (hfree₁ : Module.Free S (S ⊗[R] P.X 1))
    {M : Type u} [AddCommGroup M] [Module S M]
    (c : (((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj P
      |>.homology 1) ≃ₗ[S] M) :
    ∃ _ : Module.Finite S M, ∃ a : S, fittingIdeal S M 0 = Ideal.span {a} := by
  let Q : CochainComplex (ModuleCat.{u} S) ℤ :=
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex (.up ℤ)).obj P
  let e (i : ℤ) : Q.X i ≃ₗ[S] S ⊗[R] P.X i :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := S) (P.X i)).toLinearEquiv
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  have hrank (i : ℤ) : Module.finrank S (Q.X i) = Module.finrank R (P.X i) :=
    (e i).finrank_eq.trans (TensorProduct.isBaseChange R (P.X i) S).finrank_eq
  let : Module.Free S (Q.X 0) := Module.Free.of_equiv (e 0).symm
  let : Module.Free S (Q.X 1) := Module.Free.of_equiv (e 1).symm
  let : Module.Finite S (Q.X 0) := Module.Finite.equiv (e 0).symm
  let : Module.Finite S (Q.X 1) := Module.Finite.equiv (e 1).symm
  obtain ⟨hfinite, a, ha⟩ :=
    Q.exists_fittingIdeal_homology_one_eq_span_singleton ((hrank 0).trans (hr.trans (hrank 1).symm))
  let : Module.Finite S (Q.homology 1) := hfinite
  let : Module.Finite S M := Module.Finite.equiv c
  exact ⟨inferInstance, a, (fittingIdeal_congr c 0).symm.trans ha⟩

variable [IsDomain R] [IsNoetherianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsProper (X ↘ Spec (.of R))]

/-- For a proper flat family over an integral affine base with a cover by two affine opens,
the theta locus is effective Cartier if one residue fibre of the line bundle is acyclic. -/
theorem isEffectiveCartier_thetaLocus_of_acyclic_residueFiber
    [Flat (X ↘ Spec (.of R))] (L : InvertibleSheaf X)
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (p : PrimeSpectrum R) (h₀ : Subsingleton (Cohomology (L.residueFiber p).obj 0))
    (h₁ : Subsingleton (Cohomology (L.residueFiber p).obj 1)) :
    (L.thetaLocus (R := R)).IsEffectiveCartier := by
  obtain ⟨P, hP₀, hP₁, hP, hmodel⟩ := L.exists_twoTerm_model (R := R) hU hV hUV
  let K := p.asIdeal.ResidueField
  let F := Limits.pullback (X ↘ Spec (.of R)) (Spec.algebraMap R K)
  let : F.Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let i : F ⟶ X := pullback.fst _ _
  have hF : IsPullback i (F ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.algebraMap R K) :=
    IsPullback.of_hasPullback _ _
  rw [residueFiber_obj] at h₀ h₁
  obtain ⟨e₀⟩ := hmodel K F i hF 0
  obtain ⟨e₁⟩ := hmodel K F i hF 1
  have hr := P.finrank_eq_of_acyclic_fiber hP p e₀.toEquiv.subsingleton e₁.toEquiv.subsingleton
  have hfinite : Module.Finite R (Cohomology L.obj 1) := finite_cohomology_of_isProper R L.obj 1
  have : X.IsSeparated := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of R))
  have hnonzero : fittingIdeal R (Cohomology L.obj 1) 0 ≠ ⊥ := fun hbot ↦
    ((fittingIdeal_cohomology_one_le_asIdeal_iff L.obj hU hV (hU.inf hV) hUV p hF).mp
      (hbot ▸ bot_le)) h₁
  apply isEffectiveCartier_of_forall_exists_isOpenImmersion
  intro q
  obtain ⟨s, hs, hfree⟩ := P.exists_free_tensor_away 0 1 hP q
  let S := Localization.Away s
  let φ := Spec.algebraMap R S
  have hs₀ : s ≠ 0 := fun h ↦ hs (h ▸ q.asIdeal.zero_mem)
  have : IsDomain S := Localization.Away.isDomain hs₀
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
  let Y := Limits.pullback (X ↘ Spec (.of R)) φ
  let : Y.Over (Spec (.of S)) := ⟨pullback.snd _ _⟩
  let j : Y ⟶ X := pullback.fst _ _
  have hY : IsPullback j (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) φ := IsPullback.of_hasPullback _ _
  obtain ⟨c⟩ := hmodel S Y j hY 1
  let _ : Module.Finite R (P.X 0) := (hP 0).1
  let _ : Module.Finite R (P.X 1) := (hP 1).1
  obtain ⟨_, a, ha⟩ := exists_fittingIdeal_span_singleton_of_free_baseChange P hr hinj
    (hfree 0) (hfree 1) c
  obtain ⟨_, Fmap⟩ :=
    exists_fittingIdeal_cohomology_one_pullback_eq_map L.obj hU hV (hU.inf hV) hUV hY
  have heq := (Fmap 0).symm.trans ha
  have hdet : a ≠ 0 := by
    intro hzero
    apply hnonzero
    apply (Ideal.map_eq_bot_iff_of_injective hinj).mp
    simpa [hzero] using heq
  refine ⟨Spec (.of S), φ, inferInstance, ?_, ?_⟩
  · -- On an affine scheme the underlying map of `Spec` is prime ideal comap.
    change q ∈ Set.range (PrimeSpectrum.comap (algebraMap R S))
    rwa [PrimeSpectrum.localization_away_comap_range S s]
  · rw [thetaLocus_eq_ofIdealSpec, comap_ofIdealSpec (CommRingCat.ofHom (algebraMap R S)),
      CommRingCat.hom_ofHom, heq]
    exact isEffectiveCartier_ofIdealSpec_span_singleton (IsSMulRegular.of_ne_zero hdet)

/-- On an affine base change of a smooth proper connected curve to an integral base,
the theta locus is effective Cartier if one residue fibre of the line bundle is acyclic. -/
theorem isEffectiveCartier_thetaLocus_of_acyclic_residueFiber_of_isPullback
    {k : Type u} [Field k] [Algebra k R] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] {g : X ⟶ C} (L : InvertibleSheaf X)
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R))
    (p : PrimeSpectrum R) (h₀ : Subsingleton (Cohomology (L.residueFiber p).obj 0))
    (h₁ : Subsingleton (Cohomology (L.residueFiber p).obj 1)) :
    (L.thetaLocus (R := R)).IsEffectiveCartier := by
  have : Flat (X ↘ Spec (.of R)) := MorphismProperty.of_isPullback hX inferInstance
  obtain ⟨U, V, hU, hV, -, hUV⟩ := hX.exists_two_affine_opens_inf_of_smooth
  exact L.isEffectiveCartier_thetaLocus_of_acyclic_residueFiber hU hV hUV p h₀ h₁

end TauCeti.AlgebraicGeometry.InvertibleSheaf
