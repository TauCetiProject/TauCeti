/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Tame.PrimeExponent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CharTwist
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.CharP
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unipotent.FinTwo
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Nilpotent.Units

/-!
# Protected residual representations

A protected place has nontrivial unipotent residual inertia. In dimension two away from the
coefficient prime `p`, this supplies an order-`p` subgroup on which to detect cohomology.
We compute the inertia and arithmetic Frobenius matrices and show exactly when a finite
extension preserves protection. In any dimension, away from the coefficient prime `p`, a locally
constant protected representation is trivial on wild inertia and nontrivial at every lift of a
topological generator of `ℤ_p(1)`. A twist trivial on inertia and passage to the dual preserve the
condition in any dimension. For the matrices of a representation on a free module, protection
does not depend on the basis, and can be tested on the dual.

When `μ_p ⊂ K` and Frobenius acts unipotently, a Frobenius lift is an upper transvection in the
basis normalizing inertia, and over `𝔽_p` its product with a suitable power of a tame generator is
a Frobenius lift acting trivially.

The motivating case is the order-five inertia subgroup used by CaptainSude,
*Every elliptic curve over a CM number field is modular* (v1.0.0, 2026), Lemmas 3.1 and 3.3
and the paragraph following Lemma 5.1. We allow arbitrary residual Frobenius and coefficient
fields of any positive characteristic distinct from the residue characteristic.
-/

public section

open Matrix TauCeti ValuativeRel
open Matrix.GeneralLinearGroup

namespace MonoidHom

section Group

variable {G n R : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing R]
  {ρ : G →* GL n R} {I : Subgroup G}

/-- A representation is **protected** at an inertia subgroup if inertia has nontrivial
image consisting entirely of unipotent elements. -/
structure IsProtectedAt (ρ : G →* GL n R) (I : Subgroup G) : Prop where
  /-- Some inertia element acts nontrivially. -/
  not_le_ker : ¬ I ≤ ρ.ker
  /-- All inertia elements act unipotently. -/
  isNilpotent_sub_one : ∀ σ ∈ I, IsNilpotent ((ρ σ).val - 1)

/-- Protection is ramification together with elementwise unipotence on inertia. -/
theorem isProtectedAt_iff :
    ρ.IsProtectedAt I ↔ ¬ I ≤ ρ.ker ∧ ∀ σ ∈ I, IsNilpotent ((ρ σ).val - 1) :=
  ⟨fun h ↦ ⟨h.not_le_ker, h.isNilpotent_sub_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Over a reduced ring, protection can be tested on the characteristic polynomials
of inertia elements together with nontriviality of the inertia image. -/
theorem isProtectedAt_iff_charpoly [IsReduced R] :
    ρ.IsProtectedAt I ↔ ¬ I ≤ ρ.ker ∧
      ∀ σ ∈ I, (ρ σ).val.charpoly = (Polynomial.X - 1) ^ Fintype.card n := by
  rw [isProtectedAt_iff]
  refine and_congr_right fun _ ↦ ?_
  nontriviality R
  refine forall_congr' fun σ ↦ forall_congr' fun _ ↦ ?_
  rw [← LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff,
    LinearMap.GeneralLinearGroup.isUnipotent_iff_charpoly, GeneralLinearGroup.coe_toLin,
    Matrix.charpoly_mulVecLin, Module.finrank_pi]

/-- Protection is independent of the choice of basis. -/
@[simp]
theorem isProtectedAt_conj_iff (P : GL n R) :
    ((MulAut.conj P : GL n R →* GL n R).comp ρ).IsProtectedAt I ↔ ρ.IsProtectedAt I := by
  rw [isProtectedAt_iff, isProtectedAt_iff, ker_comp_of_injective _ _ (MulAut.conj P).injective]
  simp only [comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, Units.val_mul,
    Units.isNilpotent_conj_sub_one_iff]

/-- Pulling back a representation tests protection at the image of the subgroup. -/
theorem isProtectedAt_comp_iff {H : Type*} [Group H] (f : H →* G) {J : Subgroup H} :
    (ρ.comp f).IsProtectedAt J ↔ ρ.IsProtectedAt (J.map f) := by
  rw [isProtectedAt_iff, isProtectedAt_iff, Subgroup.map_le_iff_le_comap]
  refine and_congr Iff.rfl ⟨?_, fun h σ hσ ↦ h _ ⟨σ, hσ, rfl⟩⟩
  rintro h _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

/-- An injective change of coefficients preserves and reflects protection. -/
theorem isProtectedAt_map_iff {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    ((GeneralLinearGroup.map f).comp ρ).IsProtectedAt I ↔ ρ.IsProtectedAt I := by
  rw [isProtectedAt_iff, isProtectedAt_iff,
    ker_comp_of_injective _ _ (GeneralLinearGroup.map_injective hf)]
  refine and_congr_right fun _ ↦ forall_congr' fun σ ↦ forall_congr' fun _ ↦ ?_
  simpa only [comp_apply, LinearMap.GeneralLinearGroup.isUnipotent_toLin_iff] using
    isUnipotent_toLin_map_iff hf (ρ σ)

/-- Protection is unchanged by twists trivial on inertia. -/
theorem isProtectedAt_charTwist_iff {χ : G →* Rˣ} (hχ : I ≤ χ.ker) :
    (χ.charTwist ρ).IsProtectedAt I ↔ ρ.IsProtectedAt I := by
  have he (σ : G) (hσ : σ ∈ I) : χ.charTwist ρ σ = ρ σ := by
    rw [charTwist_apply, mem_ker.1 (hχ hσ), map_one, one_mul]
  rw [isProtectedAt_iff, isProtectedAt_iff]
  exact and_congr (not_congr (forall_congr' fun σ ↦ forall_congr' fun hσ ↦ by
    rw [mem_ker, mem_ker, he σ hσ])) (forall_congr' fun σ ↦ forall_congr' fun hσ ↦ by rw [he σ hσ])

/-- Protection is invariant under passage to the contragredient. -/
@[simp]
theorem isProtectedAt_inverseTranspose_iff :
    (((inverseTranspose : GL n R ≃* GL n R) : GL n R →* GL n R).comp ρ).IsProtectedAt I ↔
      ρ.IsProtectedAt I := by
  rw [isProtectedAt_iff, isProtectedAt_iff, ker_comp_of_injective _ _ (MulEquiv.injective _)]
  refine and_congr_right fun _ ↦ ?_
  have ht (A : Matrix n n R) : IsNilpotent (Aᵀ - 1) ↔ IsNilpotent (A - 1) := by
    rw [← isNilpotent_transpose_iff (A := A - 1), transpose_sub, transpose_one]
  simp only [comp_apply, MonoidHom.coe_ofClass, coe_inverseTranspose, ht,
    Units.isNilpotent_inv_sub_one_iff]

/-- **Protection without a basis.** The matrices of a representation `ρ` in a basis `b` are
protected at `I` exactly when `I` acts nontrivially and by unipotent endomorphisms. In particular
protection does not depend on `b`. -/
theorem isProtectedAt_unitsMap_toMatrixAlgEquiv_iff {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (b : Module.Basis n R V) :
    ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.asGroupHom).IsProtectedAt I ↔
      ¬ I ≤ ρ.ker ∧ ∀ σ ∈ I, IsNilpotent (ρ σ - 1) := by
  have hker : ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.asGroupHom).ker =
      ρ.ker := by
    ext σ
    rw [mem_ker, comp_apply, map_eq_one_iff _ (Units.map_injective
      (LinearMap.toMatrixAlgEquiv b).injective), Units.ext_iff, Representation.asGroupHom_apply,
      Units.val_one, mem_ker]
  rw [isProtectedAt_iff, hker]
  refine and_congr_right fun _ ↦ forall₂_congr fun σ _ ↦ ?_
  rw [← IsNilpotent.map_iff (LinearMap.toMatrixAlgEquiv b).injective, map_sub, map_one]
  simp [Representation.asGroupHom_apply]

/-- **Protection passes to the dual representation**, in any bases of `V` and of its dual. -/
theorem isProtectedAt_unitsMap_toMatrixAlgEquiv_dual_iff {V m : Type*} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (b : Module.Basis n R V)
    (b' : Module.Basis m R (Module.Dual R V)) :
    ((Units.map (LinearMap.toMatrixAlgEquiv b').toMonoidHom).comp
        ρ.dual.asGroupHom).IsProtectedAt I ↔
      ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
        ρ.asGroupHom).IsProtectedAt I := by
  -- In the dual basis, `σ` acts on the dual by the transpose of the matrix of `σ⁻¹`.
  have h : (Units.map (LinearMap.toMatrixAlgEquiv b.dualBasis).toMonoidHom).comp
      ρ.dual.asGroupHom = ((inverseTranspose : GL n R ≃* GL n R) : GL n R →* GL n R).comp
        ((Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp ρ.asGroupHom) := by
    refine MonoidHom.ext fun σ ↦ Units.ext ?_
    rw [comp_apply, comp_apply, comp_apply, MonoidHom.coe_ofClass, coe_inverseTranspose,
      ← map_inv, ← map_inv]
    simp [-map_inv, Representation.asGroupHom_apply, LinearMap.toMatrixAlgEquiv_eq_toMatrix,
      LinearMap.toMatrix_transpose]
  rw [isProtectedAt_unitsMap_toMatrixAlgEquiv_iff,
    ← isProtectedAt_unitsMap_toMatrixAlgEquiv_iff ρ.dual b.dualBasis, h,
    isProtectedAt_inverseTranspose_iff]

namespace IsProtectedAt

variable [IsReduced R] (h : ρ.IsProtectedAt I) {σ : G} (hσ : σ ∈ I)
include h hσ

/-- Over a reduced ring, `(ρ σ - 1) ^ n = 0` for every inertia element `σ` of a protected
representation of dimension `n`. -/
theorem sub_one_pow_card_eq_zero : ((ρ σ).val - 1) ^ Fintype.card n = 0 := by
  simpa [(isProtectedAt_iff_charpoly.mp h).2 σ hσ] using (ρ σ).val.aeval_self_charpoly

/-- Over a reduced ring, an inertia element acting nontrivially in a protected representation has a
nonzero off-diagonal entry in every basis. -/
theorem exists_ne_apply_ne_zero (h1 : ρ σ ≠ 1) : ∃ i j, i ≠ j ∧ (ρ σ).val i j ≠ 0 := by
  by_contra! hd
  have hdiag : ((ρ σ).val - 1).IsDiag := fun i j hij ↦ by simp [hd i j hij, one_apply_ne hij]
  exact h1 (Units.ext (sub_eq_zero.mp
    (hdiag.eq_zero_of_isNilpotent (h.isNilpotent_sub_one σ hσ))))

end IsProtectedAt

end Group

namespace IsProtectedAt

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime]

section

variable {k n : Type*} [CommRing k] [IsReduced k] [CharP k p] [Fintype n] [DecidableEq n]

/-- In dimension at most `p ^ r`, protected inertia elements act with order dividing `p ^ r`. -/
theorem pow_eq_one {G : Type*} [Group G] {ρ : G →* GL n k} {I : Subgroup G}
    (h : ρ.IsProtectedAt I) {r : ℕ} (hn : Fintype.card n ≤ p ^ r) (σ : G) (hσ : σ ∈ I) :
    ρ σ ^ p ^ r = 1 :=
  pow_eq_one_of_isNilpotent_sub_one (h.isNilpotent_sub_one σ hσ) hn

variable {ρ : Field.absoluteGaloisGroup K →* GL n k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K]))

include h hc hp

/-- Away from the residue characteristic, a locally constant protected representation is trivial on
wild inertia. -/
theorem wildInertiaSubgroup_le_ker : wildInertiaSubgroup K ≤ ρ.ker :=
  wildInertiaSubgroup_le_ker_of_pow_eq_one hc (hp.pow_left (Fintype.card n))
    (h.pow_eq_one (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)

/-- Away from the residue characteristic, a lift of any topological generator of `ℤ_p(1)` acts
nontrivially in a locally constant protected representation. -/
theorem apply_ne_one_of_topologicalClosure_zpowers_eq_top {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    ρ τ ≠ 1 := fun h1 ↦ h.not_le_ker <| by
  rw [← Subgroup.map_eq_bot_iff, map_inertiaSubgroup_eq_zpowers_of_pow_eq_one hc hp
    (Fintype.card n) (h.pow_eq_one (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le) hτ, h1,
    Subgroup.zpowers_one_eq_bot]

variable (hn : Fintype.card n ≤ p)
include hn

/-- Away from the residue characteristic, the inertia image of a locally constant
protected representation of dimension at most `p` has order exactly `p`. -/
theorem natCard_map_inertiaSubgroup : Nat.card ((inertiaSubgroup K).map ρ) = p :=
  natCard_map_inertiaSubgroup_of_pow_eq_one hc hp
    (by simpa only [pow_one] using h.pow_eq_one (r := 1) (by simpa using hn)) h.not_le_ker

/-- For a locally constant representation of dimension at most `p` away from the
residue characteristic, protection survives restriction precisely at ramification index
prime to `p`. -/
theorem comp_absoluteGaloisGroupExtend_iff
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
    (ι : L →ₐ[K] SeparableClosure K) :
    (ρ.comp (absoluteGaloisGroupExtend K L ι)).IsProtectedAt (inertiaSubgroup L) ↔
      ¬ p ∣ ramificationIndex K L := by
  rw [isProtectedAt_iff, inertiaSubgroup_le_ker_comp_absoluteGaloisGroupExtend_iff_dvd
    ι hc hp (by simpa only [pow_one] using h.pow_eq_one (r := 1) (by simpa using hn))
      h.not_le_ker]
  exact and_iff_left fun σ hσ ↦ h.isNilpotent_sub_one _
    ((absoluteGaloisGroupExtend_mem_inertiaSubgroup_iff ι).2 hσ)

end

variable {k : Type*} [Field k] [CharP k p] {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
  (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
  (hp : p.Coprime (ringChar 𝓀[K]))

include h in
private theorem pow_eq_one_fin_two :
    ∀ σ ∈ inertiaSubgroup K, ρ σ ^ p ^ 1 = 1 :=
  h.pow_eq_one (by simpa using (Fact.out : p.Prime).two_le)

include h hc hp

/-- A lift of any topological generator of `ℤ_p(1)` generates the residual inertia image
and acts as the standard transvection in a suitable basis. -/
theorem map_inertiaSubgroup_eq_zpowers_and_isConj {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤) :
    (inertiaSubgroup K).map ρ = Subgroup.zpowers (ρ τ) ∧ IsConj (ρ τ) (upperRightHom 1) :=
  ⟨map_inertiaSubgroup_eq_zpowers_of_pow_eq_one hc hp 1 h.pow_eq_one_fin_two hτ,
    isConj_upperRightHom_one_of_isNilpotent_sub_one (h.isNilpotent_sub_one _ τ.property)
      (h.apply_ne_one_of_topologicalClosure_zpowers_eq_top hc hp hτ)⟩

/-- In a basis normalizing a nontrivial inertia element to the standard transvection,
arithmetic Frobenius is upper triangular with diagonal ratio the residue cardinality. -/
theorem frobenius_entries {τ : inertiaSubgroup K} {P : GL (Fin 2) k}
    (hP : MulAut.conj P (ρ τ) = upperRightHom 1)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ) :
    let F := MulAut.conj P (ρ φ)
    F 1 0 = 0 ∧ F 0 0 / F 1 1 = Nat.card 𝓀[K] := by
  obtain ⟨χ, -, he⟩ :=
    exists_comp_inertiaPadicTameCharacter_of_pow_eq_one hc hp 1 h.pow_eq_one_fin_two
  have hr := congrArg χ (hφ.inertiaPadicTameCharacter_conj (hℓ := hp) τ.property)
  rw [he, map_pow, he] at hr
  have rel : ρ (φ * τ * φ⁻¹) = ρ τ ^ Nat.card 𝓀[K] := hr
  simp only [map_mul, map_inv] at rel
  have hr' := congrArg (MulAut.conj P) rel
  simp only [map_mul, map_inv, map_pow, hP, ← upperRightHom.map_nsmul_eq_pow,
    nsmul_eq_mul, mul_one, conj_upperRightHom_one_eq_iff] at hr'
  exact hr'

/-- Let `ρ` be a two-dimensional locally constant protected representation over a field of
characteristic `p` prime to the residue characteristic. If some arithmetic Frobenius lift acts by a
scalar, for instance trivially, then the residue cardinality is one in the coefficient field. -/
theorem natCast_natCard_residueField_eq_one_of_apply_mem_center {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) (hρφ : ρ φ ∈ Subgroup.center (GL (Fin 2) k)) :
    (Nat.card 𝓀[K] : k) = 1 := by
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  obtain ⟨P, hP⟩ := isConj_iff.1 (h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp
    (topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top hp hτ)).2
  obtain ⟨a, ha⟩ := (GeneralLinearGroup.center_eq_range_scalar (n := Fin 2) (R := k)).le hρφ
  have hF : MulAut.conj P (ρ φ) = ρ φ := by
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.1 hρφ P, mul_inv_cancel_right]
  have hr := (h.frobenius_entries hc hp hP hφ).2
  rw [hF, ← ha] at hr
  simpa using hr.symm

/-- When the residue cardinality equals one in the coefficient field, Frobenius is
scalar times an upper transvection in the same basis as inertia. -/
theorem exists_frobenius_eq_scalar_mul_upperRightHom {τ : inertiaSubgroup K} {P : GL (Fin 2) k}
    (hP : MulAut.conj P (ρ τ) = upperRightHom 1)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    (hq : (Nat.card 𝓀[K] : k) = 1) :
    ∃ (a : kˣ) (b : k), MulAut.conj P (ρ φ) =
      GeneralLinearGroup.scalar (Fin 2) a * upperRightHom b := by
  let F := MulAut.conj P (ρ φ)
  obtain ⟨hc', hr⟩ := h.frobenius_entries hc hp hP hφ
  have hd : F 1 1 ≠ 0 := d_ne_zero_of_c_eq_zero hc'
  have ha : F 0 0 = F 1 1 := (div_eq_one_iff_eq hd).mp (hr.trans hq)
  have hF : F = jordanGL (Units.mk0 _ hd) (F 0 1) := by
    apply Units.ext
    rw [coe_jordanGL]
    conv_lhs => rw [Matrix.eta_fin_two F.val]
    have hz : F 1 0 = 0 := hc'
    simp [hz, ha]
  rw [jordanGL_eq_scalar_mul_transvectionUnit, ← upperRightHom_eq_transvectionUnit] at hF
  exact ⟨_, _, hF⟩

end IsProtectedAt

/-- **Unipotent Frobenius at a protected place.** Let `ρ` be a two-dimensional locally constant
protected representation over a field in which the residue cardinality is one. If a Frobenius lift
acts unipotently, it is an upper transvection in the same basis as inertia. -/
theorem IsProtectedAt.exists_frobenius_eq_upperRightHom {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {k : Type*} [Field k]
    {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k} (h : ρ.IsProtectedAt (inertiaSubgroup K))
    (hc : IsLocallyConstant ρ) {τ : inertiaSubgroup K} {P : GL (Fin 2) k}
    (hP : MulAut.conj P (ρ τ) = upperRightHom 1)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    (hq : (Nat.card 𝓀[K] : k) = 1) (hu : IsNilpotent ((ρ φ).val - 1)) :
    ∃ b : k, MulAut.conj P (ρ φ) = upperRightHom b := by
  -- `#𝓀[K] = 1` in `k` forces `k` to have positive characteristic, prime to that of `𝓀[K]`.
  obtain ⟨p, _⟩ := CharP.exists k
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := CharP.charP_to_charZero k
    exact Finite.one_lt_card.ne' (Nat.cast_eq_one.1 hq)
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp0⟩
  have hp : p.Coprime (ringChar 𝓀[K]) := by
    refine (Nat.coprime_primes Fact.out (CharP.prime_ringChar 𝓀[K])).2 fun he ↦ ?_
    let := Fintype.ofFinite 𝓀[K]
    rw [Nat.card_eq_fintype_card,
      (CharP.cast_eq_zero_iff k p _).2 (he ▸ ringChar.dvd (Nat.cast_card_eq_zero _))] at hq
    exact zero_ne_one hq
  obtain ⟨a, b, hF⟩ := h.exists_frobenius_eq_scalar_mul_upperRightHom hc hp hP hφ hq
  suffices ha : a = 1 by exact ⟨b, by rw [hF, ha, map_one, one_mul]⟩
  have hu' : IsNilpotent ((MulAut.conj P (ρ φ)).val - 1) := by
    rwa [MulAut.conj_apply, Units.val_mul, Units.val_mul, Units.isNilpotent_conj_sub_one_iff]
  have hJ : GeneralLinearGroup.scalar (Fin 2) a * upperRightHom b = jordanGL a (a * b) := by
    rw [jordanGL_eq_scalar_mul_transvectionUnit, ← upperRightHom_eq_transvectionUnit,
      Units.inv_mul_cancel_left]
  obtain ⟨r, hr⟩ := hu'
  have hdet := congrArg Matrix.det hr
  rw [hF, hJ, coe_jordanGL, det_pow, det_zero] at hdet
  have := eq_zero_of_pow_eq_zero hdet
  exact Units.ext (sub_eq_zero.1 (mul_self_eq_zero.1 (by simpa [det_fin_two] using this)))

end MonoidHom

/-- A scalar times a transvection with parameter `b` becomes scalar after changing the
Frobenius lift by an integral power of the normalized inertia element exactly when `b`
comes from the integers, i.e. from the prime field in positive characteristic. -/
theorem TauCeti.IsArithFrobeniusLift.exists_mul_zpow_eq_scalar_iff
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    {k : Type*} [CommRing k] {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) k}
    {τ : inertiaSubgroup K} {P : GL (Fin 2) k} {a : kˣ} {b : k}
    (hτ : MulAut.conj P (ρ τ) = upperRightHom 1)
    (hF : MulAut.conj P (ρ φ) = GeneralLinearGroup.scalar (Fin 2) a * upperRightHom b) :
    (∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
      MulAut.conj P (ρ (φ * (τ : Field.absoluteGaloisGroup K) ^ m)) =
        GeneralLinearGroup.scalar (Fin 2) a) ↔ ∃ n : ℤ, (n : k) = b := by
  have hmul (m : ℤ) : IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) := by
    rw [hφ.isArithFrobeniusLift_iff_inv_mul_mem, inv_mul_cancel_left]
    exact (inertiaSubgroup K).zpow_mem τ.property m
  have he (m : ℤ) : MulAut.conj P (ρ (φ * (τ : Field.absoluteGaloisGroup K) ^ m)) =
      GeneralLinearGroup.scalar (Fin 2) a ↔ b + (m : k) = 0 := by
    simp only [map_mul, map_zpow, hF, hτ, mul_assoc, mul_eq_left,
      ← (upperRightHom (R := k)).map_zsmul_eq_zpow, zsmul_eq_mul, mul_one,
      ← (upperRightHom (R := k)).map_add_eq_mul]
    rw [← upperRightHom.map_zero_eq_one, injective_upperRightHom.eq_iff]
  simp only [hmul, true_and, he]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by rw [Int.cast_neg, ← eq_neg_of_add_eq_zero_left hm]⟩,
    fun ⟨n, hn⟩ ↦ ⟨-n, by simp [hn]⟩⟩

namespace MonoidHom

/-- **Frobenius lifts acting trivially.** Let `ρ` be a two-dimensional locally constant protected
representation over `𝔽_p`, with `p` prime to the residue characteristic and the residue cardinality
`≡ 1 mod p`. If a Frobenius lift `φ` acts unipotently, then `φ τ ^ m` acts trivially for some power
of a lift `τ` of a topological generator of `ℤ_p(1)`. -/
theorem IsProtectedAt.exists_isArithFrobeniusLift_mul_zpow_apply_eq_one {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
    {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) (ZMod p)}
    (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
    (hp : p.Coprime (ringChar 𝓀[K])) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤)
    {φ : Field.absoluteGaloisGroup K} (hφ : IsArithFrobeniusLift K φ)
    (hq : (Nat.card 𝓀[K] : ZMod p) = 1) (hu : IsNilpotent ((ρ φ).val - 1)) :
    ∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
      ρ (φ * (τ : Field.absoluteGaloisGroup K) ^ m) = 1 := by
  obtain ⟨P, hP⟩ := isConj_iff.1 (h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp hτ).2
  rw [← MulAut.conj_apply] at hP
  obtain ⟨b, hF⟩ := h.exists_frobenius_eq_upperRightHom hc hP hφ hq hu
  obtain ⟨m, hm, he⟩ := (hφ.exists_mul_zpow_eq_scalar_iff (a := 1) hP (by
    rw [hF, map_one, one_mul])).2 ⟨b.val, by simp⟩
  exact ⟨m, hm, (MulAut.conj P).injective (by rw [he, map_one, map_one])⟩

/-- **Normal form of inertia and Frobenius over `𝔽_p`.** Let `ρ` be a two-dimensional locally
constant protected representation over `𝔽_p`, with `p` prime to the residue characteristic and the
residue cardinality `≡ 1 mod p`, on which every Frobenius lift acts unipotently. In a suitable
basis a lift `τ` of a topological generator of `ℤ_p(1)` acts by `[[1, 1], [0, 1]]` and each
Frobenius lift `φ` by some `[[1, c], [0, 1]]`. Moreover some `φ τ ^ m`, which is again a Frobenius
lift, acts trivially. -/
theorem IsProtectedAt.exists_conj_eq_upperRightHom_and_forall_frobenius {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
    {ρ : Field.absoluteGaloisGroup K →* GL (Fin 2) (ZMod p)}
    (h : ρ.IsProtectedAt (inertiaSubgroup K)) (hc : IsLocallyConstant ρ)
    (hp : p.Coprime (ringChar 𝓀[K])) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaPadicTameCharacter K hp τ)).topologicalClosure = ⊤)
    (hq : (Nat.card 𝓀[K] : ZMod p) = 1)
    (hu : ∀ φ, IsArithFrobeniusLift K φ → IsNilpotent ((ρ φ).val - 1)) :
    ∃ P : GL (Fin 2) (ZMod p), MulAut.conj P (ρ τ) = upperRightHom 1 ∧
      ∀ φ : Field.absoluteGaloisGroup K, IsArithFrobeniusLift K φ →
        (∃ c, MulAut.conj P (ρ φ) = upperRightHom c) ∧
        ∃ m : ℤ, IsArithFrobeniusLift K (φ * (τ : Field.absoluteGaloisGroup K) ^ m) ∧
          ρ (φ * (τ : Field.absoluteGaloisGroup K) ^ m) = 1 := by
  obtain ⟨P, hP⟩ := isConj_iff.1 (h.map_inertiaSubgroup_eq_zpowers_and_isConj hc hp hτ).2
  rw [← MulAut.conj_apply] at hP
  exact ⟨P, hP, fun φ hφ ↦ ⟨h.exists_frobenius_eq_upperRightHom hc hP hφ hq (hu φ hφ),
    h.exists_isArithFrobeniusLift_mul_zpow_apply_eq_one hc hp hτ hφ hq (hu φ hφ)⟩⟩

end MonoidHom
