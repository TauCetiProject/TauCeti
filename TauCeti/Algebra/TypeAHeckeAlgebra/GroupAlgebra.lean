/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Complement
public import TauCeti.RepresentationTheory.Character.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# Group-algebra specializations of the type-A Hecke algebra

When `q = q⁻¹`, the quadratic relation is `T i * T i = 1`. For any Coxeter system `cs`
of type `A_(n-1)` on `W`, `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv` identifies the Hecke
algebra with `MonoidAlgebra R W`, sending `T i` to the simple reflection and `T_w` to the
standard group-algebra basis vector at `w`. Its inverse sends `single w r` to `r • T_w`.
In particular, both parameters `q = 1` and `q = -1` give the ordinary group algebra with
the same generator convention, over every commutative ring, including characteristic two.

Consequently, at `q = q⁻¹`, `T_v * T_w = T_(v * w)` for all `v, w : W`, and algebra maps
`TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V` correspond bijectively to `R`-linear
representations of `W` (`TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv`). The trace of a
Hecke element on such a module is then a linear function of the character of the representation
(`TauCeti.TypeAHeckeAlgebra.trace_eq_sum_trace_of_character_eq_sum`).

For the symmetric-group Coxeter system, complementation becomes the sign automorphism.
The direct comparisons at `q` and `-q`, transported through the parameter sign twist,
also differ by this sign automorphism.

The construction uses the universal property of the Hecke presentation and the basis theorem.
No finiteness, semisimplicity, or invertibility of the order of `W` is required. The Coxeter
system parameter allows a concrete group model to be used without changing the comparison.

## References

* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori-Hecke Algebras*,
  OUP (2000), Section 4.4.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open CoxeterSystem

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}

/-- At a group-algebra parameter `q = q⁻¹`, the inverse Hecke generator `(unitT q i)⁻¹` equals
`T q i`. -/
theorem val_inv_unitT_of_eq_inv (hq : q = q⁻¹) (i : Fin (n - 1)) :
    (↑(unitT q i)⁻¹ : TypeAHeckeAlgebra R q n) = T q i := by
  rw [val_inv_unitT, ← hq, sub_self, map_zero, sub_zero]

variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

private noncomputable def toGroupAlgebra (hq : q = q⁻¹) :
    TypeAHeckeAlgebra R q n →ₐ[R] MonoidAlgebra R W :=
  lift (fun i ↦ MonoidAlgebra.single (cs.simple i) 1)
    (fun i ↦ by simp [← hq, MonoidAlgebra.one_def])
    (fun {i j} h ↦ by
      have hb := mul_mul_eq_of_prod_map_braidWord (f := cs.simple) (cs.wordProd_braidWord_eq i j)
        (coxeterMatrixA_eq_three (.inl h))
      simp only [MonoidAlgebra.single_mul_single, one_mul, hb])
    (fun {i j} h ↦ by
      have hb := (commute_of_prod_map_braidWord (f := cs.simple) (cs.wordProd_braidWord_eq i j)
        (coxeterMatrixA_eq_two (.inl h))).eq
      simp only [MonoidAlgebra.single_mul_single, one_mul, hb])

private theorem toGroupAlgebra_T (hq : q = q⁻¹) (i : Fin (n - 1)) :
    toGroupAlgebra cs hq (T q i) = MonoidAlgebra.single (cs.simple i) 1 :=
  lift_T _ _ _ _ i

private theorem toGroupAlgebra_Tw (hq : q = q⁻¹) (w : W) :
    toGroupAlgebra cs hq (Tw q cs w) = MonoidAlgebra.single w 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd cs hω, map_list_prod, List.map_map]
  simp only [Function.comp_def, toGroupAlgebra_T]
  simpa only [List.map_map, Function.comp_def, MonoidAlgebra.of_apply, wordProd] using
    ((MonoidAlgebra.of R W).map_list_prod (ω.map cs.simple)).symm

private theorem toGroupAlgebra_bijective (hq : q = q⁻¹) :
    Function.Bijective (toGroupAlgebra cs hq) := by
  let e := (basisTw q cs).equiv (MonoidAlgebra.basis W R) (Equiv.refl W)
  have he : (toGroupAlgebra cs hq).toLinearMap = e.toLinearMap := by
    apply (basisTw q cs).ext
    intro w
    calc
      _ = MonoidAlgebra.single w 1 := by simp [toGroupAlgebra_Tw]
      _ = e ((basisTw q cs) w) := by
        simpa only [MonoidAlgebra.basis_apply, Equiv.refl_apply] using
          (Module.Basis.equiv_apply (basisTw q cs) w (MonoidAlgebra.basis W R)
            (Equiv.refl W)).symm
  have hf : ⇑(toGroupAlgebra cs hq) = ⇑e := congrArg DFunLike.coe he
  rw [hf]
  exact e.bijective

/-- At any unit parameter with `q = q⁻¹`, in particular at both `1` and `-1`, the type-A
Hecke algebra is the group algebra of any Coxeter system of the corresponding type.
The generator `T i` maps to `single (cs.simple i) 1` without a sign change. -/
noncomputable def groupAlgebraEquiv (hq : q = q⁻¹) :
    TypeAHeckeAlgebra R q n ≃ₐ[R] MonoidAlgebra R W :=
  AlgEquiv.ofBijective (toGroupAlgebra cs hq) (toGroupAlgebra_bijective cs hq)

/-- The group-algebra comparison sends a Hecke generator to its simple reflection. -/
@[simp]
theorem groupAlgebraEquiv_T (hq : q = q⁻¹) (i : Fin (n - 1)) :
    groupAlgebraEquiv cs hq (T q i) = MonoidAlgebra.single (cs.simple i) 1 :=
  toGroupAlgebra_T cs hq i

/-- The group-algebra comparison sends `T_w` to the standard basis vector at `w`. -/
@[simp]
theorem groupAlgebraEquiv_Tw (hq : q = q⁻¹) (w : W) :
    groupAlgebraEquiv cs hq (Tw q cs w) = MonoidAlgebra.single w 1 :=
  toGroupAlgebra_Tw cs hq w

/-- At a group-algebra parameter, PBW coordinates are the coefficients under the
canonical group-algebra comparison. -/
theorem _root_.CoxeterSystem.basisTw_repr_eq_coeff_groupAlgebraEquiv (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q n) :
    (basisTw q cs).repr x = (groupAlgebraEquiv cs hq x).coeff := by
  have h : (basisTw q cs).repr.toLinearMap =
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
        (groupAlgebraEquiv cs hq).toLinearMap := by
    apply (basisTw q cs).ext
    intro w
    have hw : groupAlgebraEquiv cs hq ((basisTw q cs) w) =
        MonoidAlgebra.single w 1 := by simp [coe_basisTw]
    simp only [LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, LinearMap.comp_apply,
      AlgEquiv.toLinearMap_apply, MonoidAlgebra.coeffLinearEquiv_apply, hw,
      MonoidAlgebra.coeff_single]
  exact LinearMap.congr_fun h x

/-- The inverse comparison sends a group-algebra monomial to the corresponding multiple of
`T_w`. -/
@[simp]
theorem groupAlgebraEquiv_symm_single (hq : q = q⁻¹) (w : W) (r : R) :
    (groupAlgebraEquiv cs hq).symm (MonoidAlgebra.single w r) = r • Tw q cs w := by
  apply (groupAlgebraEquiv cs hq).injective
  simp

/-- The specialized Hecke representation of a braid is its image in the Coxeter group,
viewed as a group-algebra basis vector. -/
@[simp]
theorem groupAlgebraEquiv_braidHom (hq : q = q⁻¹) (b : BraidGroup n) :
    groupAlgebraEquiv cs hq (braidHom R q n b : TypeAHeckeAlgebra R q n) =
      MonoidAlgebra.single (ArtinGroup.toCoxeterGroup cs b) 1 := by
  let f := (groupAlgebraEquiv cs hq).toMonoidHom.comp
    ((Units.coeHom _).comp (braidHom R q n))
  let g := (MonoidAlgebra.of R W).comp (ArtinGroup.toCoxeterGroup cs)
  have h : f.toHomUnits = g.toHomUnits := by
    apply BraidGroup.hom_ext
    intro i
    apply Units.ext
    simp only [MonoidHom.coe_toHomUnits]
    dsimp only [f, g, MonoidHom.comp_apply]
    rw [braidHom_sigma]
    simp [BraidGroup.sigma_eq_gen]
  exact congrArg Units.val (DFunLike.congr_fun h b)

/-- The group-algebra comparisons respect the Hecke tower whenever the chosen Coxeter
systems are connected by a homomorphism preserving the indexed simple reflections. -/
theorem groupAlgebraEquiv_strandIncl (hq : q = q⁻¹) {W' : Type*} [Group W']
    (cs' : CoxeterSystem (CoxeterMatrix.A ((n + 1) - 1)) W') (f : W →* W')
    (hf : ∀ i : Fin (n - 1), f (cs.simple i) = cs'.simple (Fin.castLE (by omega) i))
    (x : TypeAHeckeAlgebra R q n) :
    groupAlgebraEquiv cs' hq (strandIncl R q n x) =
      MonoidAlgebra.mapDomainAlgHom R R f (groupAlgebraEquiv cs hq x) := by
  have h : (groupAlgebraEquiv cs' hq).toAlgHom.comp (strandIncl R q n) =
      (MonoidAlgebra.mapDomainAlgHom R R f).comp (groupAlgebraEquiv cs hq).toAlgHom := by
    apply hom_ext
    intro i
    simp [hf]
  exact DFunLike.congr_fun h x

/-- At a group-algebra parameter `q = q⁻¹`, the elements `T_w` multiply as in `W`, without any
length-additivity hypothesis. -/
theorem Tw_mul_Tw_of_eq_inv (hq : q = q⁻¹) (v w : W) :
    Tw q cs v * Tw q cs w = (Tw q cs (v * w) : TypeAHeckeAlgebra R q n) :=
  (groupAlgebraEquiv cs hq).injective (by simp)

/-- At any unit parameter with `q = q⁻¹`, representations of `TypeAHeckeAlgebra R q n` on an
`R`-module `V` correspond bijectively to `R`-linear representations of `W`, by transporting algebra
maps along `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv` and `MonoidAlgebra.lift`. -/
noncomputable def groupRepresentationEquiv {V : Type*} [AddCommMonoid V] [Module R V]
    (hq : q = q⁻¹) :
    (TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V) ≃ Representation R W V where
  toFun φ := (MonoidAlgebra.lift R (Module.End R V) W).symm
    (φ.comp (groupAlgebraEquiv cs hq).symm.toAlgHom)
  invFun ρ := ρ.asAlgebraHom.comp (groupAlgebraEquiv cs hq).toAlgHom
  left_inv φ := by
    apply hom_ext
    intro i
    simp [Representation.asAlgebraHom_def]
  right_inv ρ := by
    ext w v
    simp [Representation.asAlgebraHom_def]

/-- Under `TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv`, a Hecke module `φ` acts at `w : W`
by `φ (Tw q cs w)`. -/
@[simp]
theorem groupRepresentationEquiv_apply {V : Type*} [AddCommMonoid V] [Module R V]
    (hq : q = q⁻¹) (φ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V) (w : W) :
    groupRepresentationEquiv cs hq φ w = φ (Tw q cs w) := by
  simp [groupRepresentationEquiv]

/-- The inverse of `TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv` sends `T_w` to `ρ w`. -/
@[simp]
theorem groupRepresentationEquiv_symm_apply_Tw {V : Type*} [AddCommMonoid V] [Module R V]
    (hq : q = q⁻¹) (ρ : Representation R W V) (w : W) :
    (groupRepresentationEquiv cs hq).symm ρ (Tw q cs w) = ρ w := by
  simp [groupRepresentationEquiv]

/-- The inverse of `TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv` sends `T i` to the action
of the simple reflection `cs.simple i`. -/
@[simp]
theorem groupRepresentationEquiv_symm_apply_T {V : Type*} [AddCommMonoid V] [Module R V]
    (hq : q = q⁻¹) (ρ : Representation R W V) (i : Fin (n - 1)) :
    (groupRepresentationEquiv cs hq).symm ρ (T q i) = ρ (cs.simple i) := by
  simp [groupRepresentationEquiv]

/-- The group-algebra action of `TauCeti.TypeAHeckeAlgebra.groupRepresentationEquiv` applied to a
Hecke module `φ` is `φ` transported along `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv`. -/
@[simp]
theorem asAlgebraHom_groupRepresentationEquiv {V : Type*} [AddCommMonoid V] [Module R V]
    (hq : q = q⁻¹) (φ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V) (a : MonoidAlgebra R W) :
    (groupRepresentationEquiv cs hq φ).asAlgebraHom a = φ ((groupAlgebraEquiv cs hq).symm a) := by
  simp [Representation.asAlgebraHom_def, groupRepresentationEquiv]

/-- At a group-algebra parameter, the trace of every Hecke element on a module is determined by
the character of the corresponding group representation. If that character is a finite sum of
characters of other Hecke modules, then so is the trace of every element. -/
theorem trace_eq_sum_trace_of_character_eq_sum {V : Type*} [AddCommGroup V] [Module R V]
    {ι : Type*} (s : Finset ι) {V' : ι → Type*} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (hq : q = q⁻¹) (φ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V)
    (ψ : ∀ i, TypeAHeckeAlgebra R q n →ₐ[R] Module.End R (V' i))
    (h : (groupRepresentationEquiv cs hq φ).character =
      ∑ i ∈ s, (groupRepresentationEquiv cs hq (ψ i)).character)
    (x : TypeAHeckeAlgebra R q n) :
    LinearMap.trace R V (φ x) = ∑ i ∈ s, LinearMap.trace R (V' i) (ψ i x) := by
  simpa [asAlgebraHom_groupRepresentationEquiv] using
    Representation.trace_asAlgebraHom_eq_sum_of_character_eq_sum s h (groupAlgebraEquiv cs hq x)

/-- A linear map intertwines two representations of `TypeAHeckeAlgebra R q n` at `q = q⁻¹`
exactly when it intertwines the corresponding representations of `W`. -/
theorem forall_comp_groupRepresentationEquiv_iff {V V' : Type*}
    [AddCommMonoid V] [Module R V] [AddCommMonoid V'] [Module R V'] (hq : q = q⁻¹)
    (φ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V)
    (ψ : TypeAHeckeAlgebra R q n →ₐ[R] Module.End R V') (f : V →ₗ[R] V') :
    (∀ w : W, f ∘ₗ groupRepresentationEquiv cs hq φ w =
        groupRepresentationEquiv cs hq ψ w ∘ₗ f) ↔
      ∀ x : TypeAHeckeAlgebra R q n, f ∘ₗ φ x = ψ x ∘ₗ f := by
  refine ⟨fun h x ↦ ?_, fun h w ↦ by simpa using h (Tw q cs w)⟩
  exact LinearMap.congr_fun
    ((basisTw q cs).ext (f₁ := (LinearMap.llcomp R V V V' f).comp φ.toLinearMap)
      (f₂ := (LinearMap.lcomp R V' f).comp ψ.toLinearMap)
      fun w ↦ by simpa [LinearMap.llcomp_apply', LinearMap.lcomp_apply'] using h w) x

/-- At a group-algebra parameter `q = q⁻¹`, a linear map from a module over
`TypeAHeckeAlgebra R q n` to a representation `ρ` of `W` intertwines the Hecke action with the
action of the group algebra through `TauCeti.TypeAHeckeAlgebra.groupAlgebraEquiv` as soon as it
carries the action of each generator `T i` to the action of the simple reflection `cs.simple i`. -/
theorem map_smul_eq_asAlgebraHom_groupAlgebraEquiv {M V : Type*} [AddCommMonoid M] [Module R M]
    [Module (TypeAHeckeAlgebra R q n) M] [IsScalarTower R (TypeAHeckeAlgebra R q n) M]
    [AddCommMonoid V] [Module R V] (hq : q = q⁻¹) (ρ : Representation R W V) (f : M →ₗ[R] V)
    (h : ∀ i x, f (T q i • x) = ρ (cs.simple i) (f x)) (a : TypeAHeckeAlgebra R q n) (x : M) :
    f (a • x) = ρ.asAlgebraHom (groupAlgebraEquiv cs hq a) (f x) := by
  have ha : a ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rw [groupAlgebraEquiv_T, Representation.asAlgebraHom_single_one]
    exact h i x
  | algebraMap r =>
    rw [algebraMap_smul, map_smul, AlgEquiv.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply]
  | add a b _ _ ha hb =>
    rw [add_smul, map_add, ha, hb, map_add, map_add, LinearMap.add_apply]
  | mul a b _ _ ha hb =>
    rw [mul_smul, ha, hb, map_mul, map_mul, mul_apply_eq_comp]

/-- At a group-algebra parameter, the complement automorphism is the sign twist of
the symmetric-group algebra. This comparison includes characteristic two. -/
theorem groupAlgebraEquiv_complementEquiv (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q n) :
    groupAlgebraEquiv (permCoxeterSystem n) hq (complementEquiv q n x) =
      signTwist R (Fin n) (groupAlgebraEquiv (permCoxeterSystem n) hq x) := by
  have h : (groupAlgebraEquiv (permCoxeterSystem n) hq).toAlgHom.comp
        (complementEquiv q n).toAlgHom =
      (signTwist R (Fin n)).toAlgHom.comp
        (groupAlgebraEquiv (permCoxeterSystem n) hq).toAlgHom := by
    ext i
    simp [← hq, permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i)]
  exact DFunLike.congr_fun h x

/-- The direct group-algebra specializations at `q` and `-q` differ by the sign twist
when compared through `negEquiv`. In particular this specifies the sign in the
comparison of the parameter `-1` with the parameter `1`. -/
theorem groupAlgebraEquiv_negEquiv (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q n) :
    groupAlgebraEquiv (permCoxeterSystem n) (by simp only [inv_neg, ← hq])
        (negEquiv R q n x) =
      signTwist R (Fin n) (groupAlgebraEquiv (permCoxeterSystem n) hq x) := by
  have hq' : -q = (-q)⁻¹ := by simp only [inv_neg, ← hq]
  have h : (groupAlgebraEquiv (permCoxeterSystem n) hq').toAlgHom.comp
        (negEquiv R q n).toAlgHom =
      (signTwist R (Fin n)).toAlgHom.comp
        (groupAlgebraEquiv (permCoxeterSystem n) hq).toAlgHom := by
    ext i
    simp [permCoxeterSystem_simple, BraidGroup.transposition_eq_swap,
      Equiv.Perm.sign_swap (BraidGroup.strand_ne_strandSucc i)]
  exact DFunLike.congr_fun h x

/-- The comparison with the symmetric-group algebra commutes with the transport `AlgEquiv.cast`
along an equality of strand counts, which on the group-algebra side relabels the permuted
points along `finCongr`. -/
theorem groupAlgebraEquiv_cast {m : ℕ} (h : m = n) (hq : q = q⁻¹)
    (x : TypeAHeckeAlgebra R q m) :
    groupAlgebraEquiv (permCoxeterSystem n) hq
        (AlgEquiv.cast (R := R) (A := TypeAHeckeAlgebra R q) h x) =
      MonoidAlgebra.domCongr R R (finCongr h).permCongrHom
        (groupAlgebraEquiv (permCoxeterSystem m) hq x) := by
  subst h
  ext w
  simp [← Equiv.Perm.one_def, ← Equiv.Perm.inv_def]

end TauCeti.TypeAHeckeAlgebra
