/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PHilbertClassField.RelativeHomology
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
import TauCeti.FieldTheory.Galois.FiniteLevel
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes

/-!
# Completed relative homology of a decomposition group above `p`

Let `p` be an odd prime, `K = ℚ(ζ_{p ^ n})` and `H` the `p`-Hilbert class field of `K`. Let `L/ℚ` be
a Galois extension containing `H`, possibly of infinite degree, whose inertia groups over `K` at the
primes not above `p` are trivial, for example the maximal extension of `ℚ` unramified outside `p`.
Let `P` be a prime of `L` above `p`. For a `p`-power torsion representation `M` of `Gal(H/ℚ)` on
which `Gal(H/K)` acts trivially and a complex conjugation `c` acts by `-1`, this file proves the
isomorphisms of Feng, Galatius and Venkatesh

`H₁(Gal(L/ℚ), D_P; M) ≅ H₁(Gal(H/ℚ), D_{P ∩ H}; M) ≅ H₁(Gal(H/ℚ), ⟨c⟩; M)`,

where `D` denotes decomposition groups and `c ∈ D_{P ∩ H}`. The homology of the profinite group
`Gal(L/ℚ)` is the completed relative homology `TauCeti.CompletedRelativeBarH1`, the limit over the
open normal subgroups `U` of `Gal(L/ℚ)` and the powers of an ideal `I` of the coefficient ring. The
first isomorphism is proved between the completed homologies of both pairs, for every `I`. If a
power of `I` kills `M`, the completed homology of the finite group `Gal(H/ℚ)` is its relative
homology `TauCeti.RelativeBarH1`, and the second isomorphism applies.

The first map is bijective once the classes `[σ] ⊗ m` with `σ ∈ Gal(L/H)` vanish
(`TauCeti.CompletedRelativeBarH1.map_bijective_iff_forall_mem_ker`), which can be checked at each
level `U`. Such a level is the relative homology of a quotient of `Gal(E/ℚ)` for a finite Galois
extension `E` of `ℚ` inside `L` containing `H`, and there the classes vanish by class field theory
(`TauCeti.ClassFieldTheory.relativeBarH1_mk_stabilizer_eq_zero_of_forall_apply_eq`).

As in `TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PHilbertClassField.RelativeHomology`,
`H` is any field with a `K`-isomorphism from `pHilbertClassField p K`, and `ℚ` may be replaced by a
subfield `F` of `K`.

The hypotheses on `L` hold for the maximal extension of `ℚ` unramified outside `p`: it contains `H`
by `TauCeti.ClassFieldTheory.fieldRange_le_maxUnramifiedOutside_of_algEquiv_pHilbertClassField`,
and its inertia groups outside `p` are trivial by
`TauCeti.RestrictedRamification.inertia_maxUnramifiedOutside_eq_bot`.
For an involution `c` of `L`, such as a complex conjugation, a prime `P` of `L` above `p` with
`c|_H ∈ D_{P ∩ H}` for every `n` at once is given by
`TauCeti.ClassFieldTheory.exists_isPrime_natCast_mem_forall_restrictNormalHom_mem_stabilizer`.

## Main definitions

* `TauCeti.ClassFieldTheory.completedRelativeBarH1StabilizerEquivZPowers`: the composite isomorphism
  `H₁(Gal(L/F), D_P; M) ≃ H₁(Gal(H/F), ⟨c⟩; M)`, `[g] ⊗ m ↦ [g|_H] ⊗ m`, for `M` killed by a power
  of `I`.

## Main results

* `TauCeti.ClassFieldTheory.completedRelativeBarH1_map_restrictNormalHom_bijective`: the first
  isomorphism, for every number field `K`, odd number `p` and ideal `I`. Both sides are completed,
  and only the quotients `M ⧸ I ^ j M` are assumed to be `p`-power torsion.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.5, Lemmas 7.12–7.13.
-/

public noncomputable section

open NumberField IsDedekindDomain MulAction CategoryTheory
open scoped Pointwise

universe u w

namespace TauCeti.ClassFieldTheory

variable {p n : ℕ} {K : Type} [Field K] [NumberField K] {H : Type*} [Field H] [Algebra K H]
  (e : pHilbertClassField p K ≃ₐ[K] H) {F : Type*} [Field F] [Algebra F K] [Algebra F H]
  [IsScalarTower F K H]

include e in
/-- The `p`-Hilbert class field of a number field `K` is finite over every subfield `F` of `K`, so
its Galois group over `F` is discrete. -/
private theorem discreteTopology_gal_of_algEquiv_pHilbertClassField :
    DiscreteTopology Gal(H/F) := by
  have : CharZero F := (algebraMap F K).charZero
  have : FiniteDimensional F K := .right ℚ F K
  have : FiniteDimensional K H := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F H := .trans F K H
  infer_instance

variable {L : Type*} [Field L] [Algebra K L] [Algebra H L] [IsScalarTower K H L] [Algebra F L]
  [IsScalarTower F K L] {R : Type u} [CommRing R]

omit [Algebra F H] [IsScalarTower F K H] [IsScalarTower K H L] in
include e in
/-- `relativeBarH1_toLevel_comp_mk_stabilizer_eq_zero_of_forall_apply_eq` for a normal subgroup
containing the kernel of restriction to a given finite normal extension `E` of `F` inside `L`
containing `H`. -/
private theorem relativeBarH1_toLevel_comp_mk_stabilizer_eq_zero_of_ker_le {E : Type*} [Field E]
    [NumberField E] [Algebra F E] [Algebra K E] [Algebra H E] [Algebra E L] [IsScalarTower K H E]
    [IsScalarTower H E L] [IsScalarTower K E L] [IsScalarTower F K E] [IsScalarTower F E L]
    [Normal F E] [IsGalois F L] (hodd : Odd p) (P : Ideal (𝓞 L)) [P.IsPrime]
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.under (𝓞 K) ≠ P.under (𝓞 K) →
      Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(L/F)) (J : Ideal R)
    (hM : ∀ (σ : Gal(L/K)) (m : M.V),
      M.ρ (σ.restrictScalars F) m - m ∈ J • (⊤ : Submodule R M.V))
    (htors : IsAddPGroup p (M.V ⧸ J • (⊤ : Submodule R M.V))) (N : Subgroup Gal(L/F)) [N.Normal]
    (hN : (AlgEquiv.restrictNormalHom E : Gal(L/F) →* Gal(E/F)).ker ≤ N)
    {σ : Gal(L/F)} (hσ : ∀ x : H, σ (algebraMap H L x) = algebraMap H L x) :
    RelativeBarH1.toLevel J N (stabilizer Gal(L/F) P) M ∘ₗ RelativeBarH1.mk _ M σ = 0 := by
  have : IsGalois K L := .tower_top_of_isGalois F K L
  have : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E L
  have : IsGalois F E := ⟨⟩
  have : IsGalois K E := .tower_top_of_isGalois F K E
  let r : Gal(L/F) →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  -- The level at `N` is the relative homology of a quotient `q` of `Gal(E/F)`.
  let q : Gal(E/F) →* Gal(L/F) ⧸ N := r.liftOfSurjective (AlgEquiv.restrictNormalHom_surjective L)
    ⟨QuotientGroup.mk' N, hN.trans (QuotientGroup.ker_mk' N).ge⟩
  have hq (τ : Gal(L/F)) : q (r τ) = (τ : Gal(L/F) ⧸ N) :=
    r.liftOfRightInverse_comp_apply ..
  let C := levelCoefficients J N M
  have hD : stabilizer Gal(E/F) (P.under (𝓞 E)) ≤
      ((stabilizer Gal(L/F) P).map (QuotientGroup.mk' N)).comap q := by
    rw [← Ideal.map_stabilizer_restrictNormalHom, Subgroup.map_le_iff_le_comap]
    exact fun τ hτ ↦ ⟨τ, hτ, (hq τ).symm⟩
  have hC (c : C.V) : ∃ m, (toLevelCoefficients J N M).hom m = c :=
    levelCoefficients.exists_toLevelCoefficients_eq J N c
  have key := relativeBarH1_mk_stabilizer_eq_zero_of_forall_apply_eq e (L := E) hodd
    (P.under (𝓞 E)) (fun w hw ↦ ?_) (Rep.res q C) (fun τ ↦ ?_) (fun c ↦ ?_) (σ := r σ)
    fun x ↦ (algebraMap E L).injective ?_
  · refine LinearMap.ext fun m ↦ ?_
    have := congrArg (RelativeBarH1.map q hD (𝟙 (Rep.res q C)))
      (LinearMap.congr_fun key ((toLevelCoefficients J N M).hom m))
    rw [RelativeBarH1.map_mk, hq] at this
    simpa using this
  · obtain ⟨Q, _, hQ⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L)))
    have hwQ : w.asIdeal = Q.under (𝓞 E) := Ideal.over_def Q w.asIdeal
    rw [hwQ, Ideal.under_under, Ideal.under_under] at hw
    simpa only [hwQ] using Q.isUnramifiedAt_under_of_inertia_eq_bot (hur Q inferInstance hw) E
  · obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
    have h : (AlgEquiv.restrictNormalHom E τ).restrictScalars F = r (τ.restrictScalars F) :=
      (DFunLike.congr_fun (AlgEquiv.restrictNormalHom_comp_restrictScalarsHom F E L K) τ).symm
    refine LinearMap.ext fun c ↦ ?_
    obtain ⟨m, rfl⟩ := hC c
    rw [Rep.res_obj_ρ, MonoidHom.comp_apply, h, hq, levelCoefficients.ρ_toLevelCoefficients,
      one_apply_eq_self, ← sub_eq_zero, ← map_sub]
    exact levelCoefficients.toLevelCoefficients_eq_zero J _ (hM τ m)
  · obtain ⟨m, rfl⟩ := hC c
    obtain ⟨j, hj⟩ := htors (Submodule.Quotient.mk m)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hj
    exact ⟨j, by rw [← map_nsmul, levelCoefficients.toLevelCoefficients_eq_zero J _ hj]⟩
  · rw [← IsScalarTower.algebraMap_apply]
    exact (AlgEquiv.restrictNormal_commutes σ E _).trans
      ((congrArg σ (IsScalarTower.algebraMap_apply H E L x).symm).trans (hσ x))

omit [Algebra F H] [IsScalarTower F K H] in
include e in
/-- Let `F ⊆ K ⊆ H ⊆ L` with `H` the `p`-Hilbert class field of `K`, for `p` odd, and `L/F` Galois,
possibly of infinite degree, such that the inertia groups over `K` of the primes of `L` not above
the prime of `K` below `P` are trivial. Let `M` be a representation of `Gal(L/F)` such that
`M ⧸ J M` is `p`-power torsion with trivial action of `Gal(L/K)`. Then at every open normal subgroup
`U` of `Gal(L/F)`, the classes `[σ] ⊗ m` with `σ ∈ Gal(L/H)` vanish in the level at `(J, U)` of the
homology relative to the decomposition group of `P`. -/
theorem relativeBarH1_toLevel_comp_mk_stabilizer_eq_zero_of_forall_apply_eq [IsGalois F L]
    (hodd : Odd p) (P : Ideal (𝓞 L)) [P.IsPrime]
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.under (𝓞 K) ≠ P.under (𝓞 K) →
      Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(L/F)) (J : Ideal R)
    (hM : ∀ (σ : Gal(L/K)) (m : M.V),
      M.ρ (σ.restrictScalars F) m - m ∈ J • (⊤ : Submodule R M.V))
    (htors : IsAddPGroup p (M.V ⧸ J • (⊤ : Submodule R M.V))) (U : OpenNormalSubgroup Gal(L/F))
    {σ : Gal(L/F)} (hσ : ∀ x : H, σ (algebraMap H L x) = algebraMap H L x) :
    RelativeBarH1.toLevel J U.toSubgroup (stabilizer Gal(L/F) P) M ∘ₗ
      RelativeBarH1.mk _ M σ = 0 := by
  let : Algebra F H := ((algebraMap K H).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K H := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F H L := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply F K L x).trans (IsScalarTower.algebraMap_apply K H L _)
  have : CharZero F := (algebraMap F K).charZero
  have : FiniteDimensional F K := .right ℚ F K
  have : FiniteDimensional ℚ F := .left ℚ F K
  have : NumberField F := ⟨⟩
  have : FiniteDimensional K H := e.toLinearEquiv.finiteDimensional
  have : FiniteDimensional F H := .trans F K H
  -- Choose a finite Galois extension `E` of `F` containing `H` with `Gal(L/E) ≤ U`.
  obtain ⟨E₀, hE₀⟩ := exists_ker_restrictNormalHom_subset (U.isOpen.mem_nhds U.one_mem)
  let E : FiniteGaloisIntermediateField F L :=
    E₀ ⊔ ⟨IntermediateField.normalClosure F H L⟩
  have hHE (x : H) : algebraMap H L x ∈ E.toIntermediateField :=
    (le_sup_right : _ ≤ E) ((IsScalarTower.toAlgHom F H L).fieldRange_le_normalClosure ⟨x, rfl⟩)
  have hEU : (AlgEquiv.restrictNormalHom E : Gal(L/F) →* Gal(E/F)).ker ≤ U.toSubgroup := by
    refine fun τ hτ ↦ hE₀ ?_
    rw [IntermediateField.restrictNormalHom_ker] at hτ
    rw [SetLike.mem_coe, IntermediateField.restrictNormalHom_ker]
    exact IntermediateField.fixingSubgroup_antitone (le_sup_left : E₀ ≤ E) hτ
  have : NumberField E := .of_module_finite F E
  let : Algebra H E := ((algebraMap H L).codRestrict E.toIntermediateField.toSubfield hHE).toAlgebra
  let : Algebra K E := ((algebraMap H E).comp (algebraMap K H)).toAlgebra
  have : IsScalarTower K H E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower H E L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K E L := .of_algebraMap_eq (IsScalarTower.algebraMap_apply K H L)
  have : IsScalarTower F K E := .of_algebraMap_eq fun x ↦ (algebraMap E L).injective (by
    rw [← IsScalarTower.algebraMap_apply K E L, ← IsScalarTower.algebraMap_apply F K L,
      ← IsScalarTower.algebraMap_apply F E L])
  exact relativeBarH1_toLevel_comp_mk_stabilizer_eq_zero_of_ker_le e (E := E) hodd P hur M J hM
    htors _ hEU hσ

variable [IsScalarTower F H L] [IsGalois F L] [Normal F H]

include e in
/-- **Completed relative homology descends to the `p`-Hilbert class field.** Let `p` be an odd
number and `L/F` a Galois extension, possibly of infinite degree, with `F ⊆ K ⊆ H ⊆ L`, where `H` is
the `p`-Hilbert class field of `K` and the inertia groups over `K` of the primes of `L` not above
the prime of `K` below `P` are trivial. For a representation `M` of `Gal(H/F)` on which `Gal(H/K)`
acts trivially and whose quotients `M ⧸ I ^ j M` are `p`-power torsion, restriction to `H` induces
an isomorphism from the completed relative homology of `Gal(L/F)` and the decomposition group of `P`
to that of `Gal(H/F)` and the decomposition group of `P ∩ H`. -/
theorem completedRelativeBarH1_map_restrictNormalHom_bijective (I : Ideal R) (hodd : Odd p)
    (P : Ideal (𝓞 L)) [P.IsPrime]
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.under (𝓞 K) ≠ P.under (𝓞 K) →
      Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(H/F)) (hM : ∀ σ : Gal(H/K), M.ρ (σ.restrictScalars F) = 1)
    (htors : ∀ j : ℕ, IsAddPGroup p (M.V ⧸ I ^ j • (⊤ : Submodule R M.V))) :
    Function.Bijective (CompletedRelativeBarH1.map I (AlgEquiv.restrictNormalHom H)
      (MonoidHom.continuous_of_algebraMap_apply_eq _ (AlgEquiv.restrictNormal_commutes · H))
      (Subgroup.map_le_iff_le_comap.1 (Ideal.map_stabilizer_restrictNormalHom P).le) (𝟙 _) :
      CompletedRelativeBarH1 I (stabilizer Gal(L/F) P)
          (Rep.res (AlgEquiv.restrictNormalHom H) M) →L[R]
        CompletedRelativeBarH1 I (stabilizer Gal(H/F) (P.under (𝓞 H))) M) := by
  have : DiscreteTopology Gal(H/F) := discreteTopology_gal_of_algEquiv_pHilbertClassField e
  refine (CompletedRelativeBarH1.map_bijective_iff_forall_mem_ker _ (fun _ _ ↦ isOpen_discrete _)
    (Ideal.map_stabilizer_restrictNormalHom P) (AlgEquiv.restrictNormalHom_surjective L)
    Function.bijective_id).2 fun σ hσ ↦ LinearMap.ext fun m ↦
      CompletedRelativeBarH1.ext fun U j ↦ ?_
  have h := relativeBarH1_toLevel_comp_mk_stabilizer_eq_zero_of_forall_apply_eq e hodd P hur
    (Rep.res (AlgEquiv.restrictNormalHom H) M) (I ^ j) (fun τ m ↦ ?_) (htors j) U
    ((AlgEquiv.restrictNormal_eq_one_iff_algebraMap F H L σ).1 hσ)
  · simpa using LinearMap.congr_fun h m
  · have : Normal K H := .tower_top_of_normal F K H
    have h : AlgEquiv.restrictNormalHom H (τ.restrictScalars F) =
        (AlgEquiv.restrictNormalHom H τ).restrictScalars F :=
      DFunLike.congr_fun (AlgEquiv.restrictNormalHom_comp_restrictScalarsHom F H L K) τ
    rw [Rep.res_obj_ρ, MonoidHom.comp_apply, h, hM, one_apply_eq_self, sub_self]
    exact zero_mem _

section Cyclotomic

variable (n) [Fact p.Prime] [IsCyclotomicExtension {p ^ n} ℚ K]

/-- **Completed relative homology of a decomposition group above `p`** (Feng, Galatius and
Venkatesh, §7.5). Let `p` be an odd prime, `H` the `p`-Hilbert class field of `K = ℚ(ζ_{p ^ n})`,
and `L/F` a Galois extension, possibly of infinite degree, with `F ⊆ K ⊆ H ⊆ L`, whose inertia
groups over `K` at the primes not above `p` are trivial. Let `P` be a prime of `L` above `p` and `c`
an element of the decomposition group of `P ∩ H`, for example a complex conjugation fixing `P ∩ H`.
For a `p`-power torsion representation `M` of `Gal(H/F)`, killed by a power of `I`, on which
`Gal(H/K)` acts trivially and `c` acts by `-1`, this is the isomorphism
`H₁(Gal(L/F), D_P; M) ≃ H₁(Gal(H/F), ⟨c⟩; M)` sending `[g] ⊗ m` to `[g|_H] ⊗ m`. -/
def completedRelativeBarH1StabilizerEquivZPowers (hodd : p ≠ 2) {P : Ideal (𝓞 L)} [P.IsPrime]
    (hP : (p : 𝓞 L) ∈ P)
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (p : 𝓞 L) ∉ Q → Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(H/F)) {I : Ideal R} {j : ℕ} (hI : I ^ j • (⊤ : Submodule R M.V) = ⊥)
    (hM : ∀ σ : Gal(H/K), M.ρ (σ.restrictScalars F) = 1) (htors : IsAddPGroup p M.V)
    {c : Gal(H/F)} (hc : c ∈ stabilizer Gal(H/F) (P.under (𝓞 H))) (hneg : ∀ m, M.ρ c m = -m) :
    CompletedRelativeBarH1 I (stabilizer Gal(L/F) P)
        (Rep.res (AlgEquiv.restrictNormalHom H) M) ≃ₗ[R]
      RelativeBarH1 (Subgroup.zpowers c) M :=
  have : DiscreteTopology Gal(H/F) := discreteTopology_gal_of_algEquiv_pHilbertClassField e
  ((LinearEquiv.ofBijective _ (completedRelativeBarH1_map_restrictNormalHom_bijective e I
      ((Fact.out : p.Prime).odd_of_ne_two hodd) P
      (fun Q _ hQ ↦ hur Q inferInstance fun hpQ ↦
        hQ (IsCyclotomicExtension.Rat.under_eq_under_of_natCast_mem p n K hpQ hP))
      M hM fun j ↦ htors.of_surjective (I ^ j • (⊤ : Submodule R M.V)).mkQ.toAddMonoidHom
        (Submodule.mkQ_surjective _))).trans
    (LinearEquiv.ofBijective _
      (CompletedRelativeBarH1.of_bijective_of_pow_smul_top_eq_bot hI)).symm).trans
  (relativeBarH1ZPowersEquivStabilizer n e hodd (P := P.under (𝓞 H))
    (by simpa [Ideal.under_def] using hP) M htors hc hneg).symm

/-- The isomorphism `completedRelativeBarH1StabilizerEquivZPowers` restricts Galois elements to
`H`. This determines it, as the classes `[g] ⊗ m` generate `H₁(Gal(H/F), ⟨c⟩; M)` and
`Gal(L/F) → Gal(H/F)` is surjective. -/
@[simp]
theorem completedRelativeBarH1StabilizerEquivZPowers_of_mk (hodd : p ≠ 2) {P : Ideal (𝓞 L)}
    [P.IsPrime] (hP : (p : 𝓞 L) ∈ P)
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (p : 𝓞 L) ∉ Q → Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(H/F)) {I : Ideal R} {j : ℕ} (hI : I ^ j • (⊤ : Submodule R M.V) = ⊥)
    (hM : ∀ σ : Gal(H/K), M.ρ (σ.restrictScalars F) = 1) (htors : IsAddPGroup p M.V)
    {c : Gal(H/F)} (hc : c ∈ stabilizer Gal(H/F) (P.under (𝓞 H))) (hneg : ∀ m, M.ρ c m = -m)
    (g : Gal(L/F)) (m : M.V) :
    completedRelativeBarH1StabilizerEquivZPowers n e hodd hP hur M hI hM htors hc hneg
        (CompletedRelativeBarH1.of I _ _
          (RelativeBarH1.mk _ (Rep.res (AlgEquiv.restrictNormalHom H) M) g m)) =
      RelativeBarH1.mk (Subgroup.zpowers c) M (AlgEquiv.restrictNormalHom H g) m := by
  simp [completedRelativeBarH1StabilizerEquivZPowers]

@[simp]
theorem completedRelativeBarH1StabilizerEquivZPowers_symm_mk (hodd : p ≠ 2) {P : Ideal (𝓞 L)}
    [P.IsPrime] (hP : (p : 𝓞 L) ∈ P)
    (hur : ∀ Q : Ideal (𝓞 L), Q.IsPrime → (p : 𝓞 L) ∉ Q → Q.inertia Gal(L/K) = ⊥)
    (M : Rep.{w} R Gal(H/F)) {I : Ideal R} {j : ℕ} (hI : I ^ j • (⊤ : Submodule R M.V) = ⊥)
    (hM : ∀ σ : Gal(H/K), M.ρ (σ.restrictScalars F) = 1) (htors : IsAddPGroup p M.V)
    {c : Gal(H/F)} (hc : c ∈ stabilizer Gal(H/F) (P.under (𝓞 H))) (hneg : ∀ m, M.ρ c m = -m)
    (g : Gal(L/F)) (m : M.V) :
    (completedRelativeBarH1StabilizerEquivZPowers n e hodd hP hur M hI hM htors hc hneg).symm
        (RelativeBarH1.mk (Subgroup.zpowers c) M (AlgEquiv.restrictNormalHom H g) m) =
      CompletedRelativeBarH1.of I _ _
        (RelativeBarH1.mk _ (Rep.res (AlgEquiv.restrictNormalHom H) M) g m) := by
  rw [LinearEquiv.symm_apply_eq, completedRelativeBarH1StabilizerEquivZPowers_of_mk]

end Cyclotomic

end TauCeti.ClassFieldTheory
