/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# A presentation of parabolic Hecke permutation modules

The principal left ideal `H C_J(q)` has the presentation with one generator and relations
`T_j = q` for `j ∈ J`. In particular, it represents simultaneous `q`-eigenvectors for the
parabolic generators in any left Hecke module. This is an integral presentation: neither
quantum factorials nor the difference of the two Hecke eigenvalues is inverted. It therefore
continues to hold at roots of unity and in positive characteristic.

The presentation allows maps between permutation modules to be specified by eigenvectors,
as in the construction of Garnir maps and Specht module quotients. Its proof uses the
minimal-coset basis of the principal ideal, rather than a normalized idempotent.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable (J : Set (Fin (n - 1))) [Finite (cs.parabolic J)]

/-- The left ideal of relations `T_j - q`, for `j ∈ J`. Its quotient is a left module,
not an algebra quotient. -/
def permutationRelations (q : Rˣ) (J : Set (Fin (n - 1))) : Ideal (TypeAHeckeAlgebra R q n) :=
  Ideal.span ((fun i ↦ T q i - algebraMap R _ (q : R)) '' J)

/-- The defining left ideal, with scalar `q` regarded as an element of the Hecke algebra. -/
theorem permutationRelations_def :
    permutationRelations q J =
      Ideal.span ((fun i ↦ T q i - algebraMap R _ (q : R)) '' J) := (rfl)

/-- Each defining relation belongs to the relation ideal. -/
theorem T_sub_mem_permutationRelations {i : Fin (n - 1)} (hi : i ∈ J) :
    T q i - algebraMap R _ (q : R) ∈ permutationRelations q J := by
  rw [permutationRelations_def]
  exact Ideal.subset_span ⟨i, hi, rfl⟩

/-- Multiplication by the unnormalized row symmetrizer, with codomain its principal left ideal. -/
noncomputable def permutationModuleMk :
    TypeAHeckeAlgebra R q n →ₗ[TypeAHeckeAlgebra R q n] permutationModule (q := q) cs J :=
  LinearMap.toSpanSingleton _ _
    ⟨parabolicEigenSum cs J (q : R), (mem_permutationModule_iff cs J _).mpr ⟨1, one_mul _⟩⟩

/-- The canonical map is right multiplication by `C_J(q)`. -/
@[simp]
theorem coe_permutationModuleMk (x : TypeAHeckeAlgebra R q n) :
    (permutationModuleMk cs J x : TypeAHeckeAlgebra R q n) =
      x * parabolicEigenSum cs J (q : R) := (rfl)

/-- Every element of the permutation module is obtained from its cyclic generator. -/
theorem permutationModuleMk_surjective :
    Function.Surjective (permutationModuleMk (q := q) cs J) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (mem_permutationModule_iff cs J x).mp hx
  exact ⟨y, Subtype.ext hy⟩

/-- Each parabolic generator acts on the cyclic generator by `q`. -/
@[simp]
theorem T_smul_permutationModuleMk_one {i : Fin (n - 1)} (hi : i ∈ J) :
    T q i • permutationModuleMk (q := q) cs J 1 =
      (q : R) • permutationModuleMk cs J 1 := by
  apply Subtype.ext
  simp [T_mul_parabolicEigenSum (q := q) cs J (a := (q : R)) (by simp [sub_mul]) hi]

private theorem permutationRelations_le_torsionOf :
    permutationRelations q J ≤
      Ideal.torsionOf (TypeAHeckeAlgebra R q n) _ (parabolicEigenSum (q := q) cs J (q : R)) := by
  rw [permutationRelations_def]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  apply (Ideal.mem_torsionOf_iff _ _).mpr
  rw [smul_eq_mul, sub_mul, sub_eq_zero]
  simpa [Algebra.smul_def] using
    congrArg Subtype.val (T_smul_permutationModuleMk_one (q := q) cs J hi)

private theorem mkQ_mul_T (x : TypeAHeckeAlgebra R q n) {i : Fin (n - 1)} (hi : i ∈ J) :
    (permutationRelations q J).mkQ (x * T q i) =
      (q : R) • (permutationRelations q J).mkQ x := by
  simp only [Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_smul]
  apply (Submodule.Quotient.eq _).mpr
  rw [Algebra.smul_def, Algebra.commutes (q : R) x, ← mul_sub]
  exact Ideal.mul_mem_left _ x (T_sub_mem_permutationRelations J hi)

private theorem mkQ_mul_word (ω : List (Fin (n - 1))) (hω : ∀ i ∈ ω, i ∈ J)
    (x : TypeAHeckeAlgebra R q n) :
    (permutationRelations q J).mkQ (x * (ω.map (T q)).prod) =
      (q : R) ^ ω.length • (permutationRelations q J).mkQ x := by
  induction ω generalizing x with
  | nil => simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ih (fun j hj ↦ hω j (by simp [hj])),
      mkQ_mul_T J x (hω i (by simp)), smul_smul, List.length_cons, ← pow_succ]

omit [Finite (cs.parabolic J)] in
private theorem mkQ_mul_Tw {v : W} (hv : v ∈ cs.parabolic J)
    (x : TypeAHeckeAlgebra R q n) :
    (permutationRelations q J).mkQ (x * Tw q cs v) =
      (q : R) ^ cs.length v • (permutationRelations q J).mkQ x := by
  obtain ⟨ω, hred, hω, rfl⟩ := cs.exists_isReduced_wordProd_eq_of_mem_parabolic hv
  rw [Tw_wordProd cs hred, hred.eq]
  exact mkQ_mul_word J ω hω x

/-- The annihilator of the cyclic generator is exactly the left ideal generated by
`T_j - q`. This remains true when the symmetrizer squares to zero. -/
theorem torsionOf_parabolicEigenSum :
    Ideal.torsionOf (TypeAHeckeAlgebra R q n) _ (parabolicEigenSum (q := q) cs J (q : R)) =
      permutationRelations q J := by
  classical
  let S : permutationModule (q := q) cs J →ₗ[R]
      TypeAHeckeAlgebra R q n ⧸ permutationRelations q J :=
    (permutationModuleBasis cs J).constr R fun d ↦
      (permutationRelations q J).mkQ (Tw q cs d)
  have hs (x : TypeAHeckeAlgebra R q n) :
      S (permutationModuleMk cs J x) = (permutationRelations q J).mkQ x := by
    have heq : S.comp ((permutationModuleMk cs J).restrictScalars R) =
        ((permutationRelations q J).mkQ.restrictScalars R) := by
      apply (basisTw q cs).ext
      intro w
      obtain ⟨⟨d, v⟩, rfl⟩ := (cs.minimalCosetRepProdParabolicEquiv J).surjective w
      simp only [CoxeterSystem.minimalCosetRepProdParabolicEquiv_apply, coe_basisTw,
        LinearMap.comp_apply, LinearMap.restrictScalars_apply]
      rw [← Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep d.property v.property),
        mkQ_mul_Tw cs J v.property]
      have hp : permutationModuleMk cs J (Tw q cs d * Tw q cs v) =
          (q : R) ^ cs.length v • permutationModuleBasis cs J d := by
        apply Subtype.ext
        simp only [coe_permutationModuleMk, Submodule.coe_smul_of_tower,
          coe_permutationModuleBasis]
        rw [mul_assoc, Tw_mul_parabolicEigenSum cs J (by simp [sub_mul]) v.property,
          mul_smul_comm]
      rw [hp, map_smul, Module.Basis.constr_basis]
    exact LinearMap.congr_fun heq x
  refine le_antisymm (fun x hx ↦ ?_) (permutationRelations_le_torsionOf cs J)
  have hx0 : permutationModuleMk cs J x = 0 :=
    Subtype.ext ((Ideal.mem_torsionOf_iff _ _).mp hx)
  apply (Submodule.Quotient.mk_eq_zero _).mp
  rw [← Submodule.mkQ_apply, ← hs x, hx0, map_zero]

/-- The one-generator presentation of the permutation module as a quotient left module. -/
noncomputable def permutationModuleQuotientEquiv :
    (TypeAHeckeAlgebra R q n ⧸ permutationRelations q J) ≃ₗ[TypeAHeckeAlgebra R q n]
      permutationModule (q := q) cs J :=
  (Submodule.quotEquivOfEq _ _ (torsionOf_parabolicEigenSum cs J).symm).trans
    ((Ideal.quotTorsionOfEquivSpanSingleton (TypeAHeckeAlgebra R q n) _
      (parabolicEigenSum (q := q) cs J (q : R))).trans
        (LinearEquiv.ofEq _ _ (permutationModule_def cs J).symm))

/-- The quotient presentation sends the class of `h` to `h C_J(q)`. -/
@[simp]
theorem permutationModuleQuotientEquiv_mk (h : TypeAHeckeAlgebra R q n) :
    permutationModuleQuotientEquiv cs J (Submodule.Quotient.mk h) =
      permutationModuleMk (q := q) cs J h := by
  apply Subtype.ext
  simp [permutationModuleQuotientEquiv, Submodule.quotEquivOfEq_mk, LinearEquiv.coe_ofEq_apply]

/-- The inverse presentation sends `h C_J(q)` to the class of `h`. -/
@[simp]
theorem permutationModuleQuotientEquiv_symm_mk (h : TypeAHeckeAlgebra R q n) :
    (permutationModuleQuotientEquiv cs J).symm (permutationModuleMk cs J h) =
      Submodule.Quotient.mk h := by
  rw [LinearEquiv.symm_apply_eq, permutationModuleQuotientEquiv_mk]

section UniversalProperty

variable {V : Type*} [AddCommGroup V] [Module R V]
variable [Module (TypeAHeckeAlgebra R q n) V] [IsScalarTower R (TypeAHeckeAlgebra R q n) V]

omit [Module R V] [IsScalarTower R (TypeAHeckeAlgebra R q n) V] in
/-- A homomorphism from the permutation module is determined by its cyclic generator. -/
@[ext]
theorem permutationModuleHom_ext
    {f g : permutationModule (q := q) cs J →ₗ[TypeAHeckeAlgebra R q n] V}
    (h : f (permutationModuleMk cs J 1) = g (permutationModuleMk cs J 1)) : f = g := by
  have heq : f.comp (permutationModuleMk cs J) = g.comp (permutationModuleMk cs J) :=
    LinearMap.ext_ring h
  exact LinearMap.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := permutationModuleMk_surjective cs J x
    exact LinearMap.congr_fun heq a

private theorem ker_permutationModuleMk_le_ker_toSpanSingleton (v : V)
    (hv : ∀ i ∈ J, T q i • v = (q : R) • v) :
    LinearMap.ker (permutationModuleMk (q := q) cs J) ≤
      LinearMap.ker (LinearMap.toSpanSingleton (TypeAHeckeAlgebra R q n) V v) := by
  have hker : LinearMap.ker (permutationModuleMk (q := q) cs J) ≤ permutationRelations q J := by
    intro x hx
    rw [← torsionOf_parabolicEigenSum cs J, Ideal.mem_torsionOf_iff]
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hx)
  refine hker.trans ?_
  rw [permutationRelations_def]
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  simp [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, sub_smul, hv i hi]

/-- Extend a simultaneous `q`-eigenvector for the parabolic generators to a Hecke-module
homomorphism. No normalization of `C_J(q)` is needed. -/
noncomputable def permutationModuleLift (v : V)
    (hv : ∀ i ∈ J, T q i • v = (q : R) • v) :
    permutationModule (q := q) cs J →ₗ[TypeAHeckeAlgebra R q n] V :=
  (permutationModuleMk cs J).liftOfSurjective (permutationModuleMk_surjective cs J)
    ⟨LinearMap.toSpanSingleton _ V v,
      ker_permutationModuleMk_le_ker_toSpanSingleton cs J v hv⟩

/-- The lifted map sends `h C_J(q)` to `h • v`. -/
@[simp]
theorem permutationModuleLift_mk (v : V) (hv : ∀ i ∈ J, T q i • v = (q : R) • v)
    (h : TypeAHeckeAlgebra R q n) :
    permutationModuleLift cs J v hv (permutationModuleMk cs J h) = h • v := by
  exact LinearMap.equivOfSurjective_apply _ _

/-- On the minimal-coset basis, the lifted map applies the corresponding PBW element to `v`. -/
@[simp]
theorem permutationModuleLift_basis (v : V) (hv : ∀ i ∈ J, T q i • v = (q : R) • v)
    (d : {d : W // cs.IsMinimalCosetRep J d}) :
    permutationModuleLift cs J v hv (permutationModuleBasis cs J d) = Tw q cs d • v := by
  have hd : permutationModuleBasis cs J d = permutationModuleMk (q := q) cs J (Tw q cs d) :=
    Subtype.ext (coe_permutationModuleBasis cs J d)
  rw [hd, permutationModuleLift_mk]

/-- **The universal property of the integral permutation module:** a vector is the image of
its cyclic generator under a unique module homomorphism exactly when all the parabolic
Hecke generators act on it by `q`. -/
theorem existsUnique_permutationModuleHom_iff (v : V) :
    (∃! f : permutationModule (q := q) cs J →ₗ[TypeAHeckeAlgebra R q n] V,
      f (permutationModuleMk cs J 1) = v) ↔ ∀ i ∈ J, T q i • v = (q : R) • v := by
  constructor
  · rintro ⟨f, hf, -⟩ i hi
    rw [← hf, ← map_smul, T_smul_permutationModuleMk_one cs J hi]
    exact (f.restrictScalars R).map_smul _ _
  · intro hv
    refine ⟨permutationModuleLift cs J v hv, ?_, ?_⟩
    · simp
    · intro f hf
      apply permutationModuleHom_ext cs J
      simpa using hf

end UniversalProperty

end TauCeti.TypeAHeckeAlgebra
