/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DoubleAffineHeckeAlgebra.UpperShear
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic
public import TauCeti.GroupTheory.Perm.Coxeter
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import TauCeti.Algebra.Group.Action.List
import TauCeti.LinearAlgebra.End.Basic
import TauCeti.RingTheory.SplitAlgebra.Basic

/-!
# The spherical corner of the cyclic GL double affine Hecke algebra

The cyclic presentation uses the quadratic relation `(Tᵢ - t)(Tᵢ + 1) = 0`.
Over a scalar extension with `v² = t`, the generators of `TauCeti.TypeAHeckeAlgebra`
act by `v⁻¹ Tᵢ`. Thus the weights in `TypeAHeckeAlgebra.parabolicEigenSum` cancel
the rescaling, giving the sum of the unscaled reduced products over all permutations.
The sum and the corner are defined over the original ring. Adjoining a formal square
root suffices to transfer the two eigenvalue identities even in characteristic two.

The projector fixes exactly the common `t`-eigenspace. The spherical algebra is its
corner in the cyclic algebra. The restricted upper shear fixes every compressed
Laurent color in the `X` variables, as needed for the first-column slope convention.

For the spherical algebra and the elementary automorphisms see Schiffmann and Vasserot,
*The elliptic Hall algebra, Cherednik Hecke algebras and Macdonald polynomials*, §2.2,
and Cherednik, *Jones polynomials of torus knots via DAHA*, §2.1.
-/

public section

noncomputable section

namespace TauCeti.DoubleAffineHeckeAlgebra

open TypeAHeckeAlgebra

variable {k A : Type*} [CommRing k] [Semiring A] [Algebra k A] {q t : kˣ} {n : ℕ}

local notation "W" => Equiv.Perm (Fin (n + 1))
local notation "cs" => permCoxeterSystem (n + 1)

namespace CyclicData

variable (d : CyclicData k A q t n)

/-- The finite Hecke element of a permutation in the cyclic normalization.
As for `CoxeterMatrix.HeckeAlgebra.Tw`, the reduced expression is immaterial. -/
def Tw (w : W) : A := (((cs).reducedWord w).map fun i ↦ (d.T i : A)).prod

/-- The product along the chosen reduced word. -/
theorem Tw_def (w : W) :
    d.Tw w = (((cs).reducedWord w).map fun i ↦ (d.T i : A)).prod := (rfl)

/-- Any reduced expression computes the unscaled product. -/
theorem Tw_wordProd {l : List (Fin n)} (hl : (cs).IsReduced l) :
    d.Tw ((cs).wordProd l) = (l.map fun i ↦ (d.T i : A)).prod := by
  rw [Tw_def]
  refine matsumoto (cs) (fun i ↦ (d.T i : A)) ?_ ((cs).isReduced_reducedWord _) hl
    ((cs).wordProd_reducedWord _)
  apply prod_map_braidWord_coxeterMatrixA
  · rintro i j (h | h)
    · exact (d.distant i j h).units_val.eq
    · exact (d.distant j i h).units_val.symm.eq
  · rintro i j (h | h)
    · exact congrArg Units.val (d.braid i j h)
    · exact congrArg Units.val (d.braid j i h).symm

@[simp]
theorem Tw_one : d.Tw 1 = 1 := by simp [Tw_def]

@[simp]
theorem Tw_simple (i : Fin n) : d.Tw ((cs).simple i) = d.T i := by
  simpa using d.Tw_wordProd (l := [i]) (by simp [CoxeterSystem.IsReduced])

/-- The finite symmetrizer before division by the length generating function. -/
def symmetrizerSum : A := ∑ w : W, d.Tw w

theorem symmetrizerSum_def : d.symmetrizerSum = ∑ w : W, d.Tw w := (rfl)

section Comparison

variable {S B : Type*} [CommRing S] [Algebra k S] [Semiring B] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] (f : A →ₐ[k] B) {v : Sˣ}
  (hv : (v : S) ^ 2 = algebraMap k S t)

include hv in
private theorem normalized_quadratic (i : Fin n) :
    ((↑v⁻¹ : S) • f (d.T i)) * ((↑v⁻¹ : S) • f (d.T i)) =
      ((v : S) - ↑v⁻¹) • ((↑v⁻¹ : S) • f (d.T i)) + 1 := by
  have ht : f (d.T i) * f (d.T i) =
      ((v : S) ^ 2 - 1) • f (d.T i) + (v : S) ^ 2 • (1 : B) := by
    rw [hv, ← map_one (algebraMap k S), ← map_sub, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, ← map_mul, d.quadratic]
    simp only [map_add, map_mul, AlgHom.commutes, Algebra.smul_def, mul_one]
  have h : (↑v⁻¹ : S) * ((v : S) ^ 2 - 1) = (v : S) - ↑v⁻¹ := by
    rw [mul_sub, sq, ← mul_assoc, Units.inv_mul, one_mul, mul_one]
  rw [smul_mul_assoc, mul_smul_comm, ht, smul_add, smul_smul, h, smul_add,
    smul_comm (↑v⁻¹ : S) ((v : S) - ↑v⁻¹)]
  simp [smul_smul, sq, ← mul_assoc]

/-- The finite Hecke representation after a change of scalars admitting `v² = t`.
Take `f` to be the identity when the root already belongs to the base ring. -/
def finiteHeckeHom : TypeAHeckeAlgebra S v (n + 1) →ₐ[S] B :=
  TypeAHeckeAlgebra.lift (fun i ↦ (↑v⁻¹ : S) • f (d.T i))
    (d.normalized_quadratic f hv)
    (by
      intro i j h
      have hb := congrArg (fun u : Aˣ ↦ f u) (d.braid i j h)
      simp only [Units.val_mul, map_mul] at hb
      simp only [smul_mul_assoc, mul_smul_comm, hb])
    (by
      intro i j h
      simp only [smul_mul_assoc, mul_smul_comm, ((d.distant i j h).units_val.map f).eq])

/-- The finite generator in the symmetric quadratic convention. -/
@[simp]
theorem finiteHeckeHom_T (i : Fin n) :
    d.finiteHeckeHom f hv (TypeAHeckeAlgebra.T (n := n + 1) v i) = (↑v⁻¹ : S) • f (d.T i) := by
  simp only [finiteHeckeHom, TypeAHeckeAlgebra.lift_T]

/-- Multiplying the normalized generator by `v` recovers the original crossing. -/
theorem finiteHeckeHom_smul_T (i : Fin n) :
    d.finiteHeckeHom f hv ((v : S) • TypeAHeckeAlgebra.T (n := n + 1) v i) = f (d.T i) := by
  rw [map_smul, finiteHeckeHom_T, smul_smul, Units.mul_inv, one_smul]

/-- The weight `v^ℓ(w)` cancels exactly the rescaling along a reduced expression. -/
@[simp]
theorem smul_finiteHeckeHom_Tw (w : W) :
    (v : S) ^ (cs).length w • d.finiteHeckeHom f hv (TypeAHeckeAlgebra.Tw v (cs) w) =
      f (d.Tw w) := by
  obtain ⟨l, hl, rfl⟩ := (cs).exists_isReduced w
  rw [← map_smul, TypeAHeckeAlgebra.Tw_wordProd (cs) hl, d.Tw_wordProd hl, hl.eq]
  have hprod := List.prod_hom₂ l (fun (a : S) (x : TypeAHeckeAlgebra S v (n + 1)) ↦ a • x)
    (fun _ _ _ _ ↦ (smul_mul_smul_comm _ _ _ _).symm) (one_smul _ _)
    (fun _ ↦ (v : S)) (TypeAHeckeAlgebra.T v)
  rw [List.map_const', List.prod_replicate] at hprod
  rw [← hprod]
  simp only [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ d.finiteHeckeHom_smul_T f hv i)

/-- The weighted full row sum maps to the unweighted sum of cyclic Hecke products. -/
@[simp]
theorem finiteHeckeHom_parabolicEigenSum :
    d.finiteHeckeHom f hv (parabolicEigenSum (cs) Set.univ (v : S)) =
      f d.symmetrizerSum := by
  classical
  let := Fintype.ofFinite ((cs).parabolic Set.univ)
  rw [parabolicEigenSum_eq_sum,
    (cs).sum_parabolic_univ (fun w ↦ (v : S) ^ (cs).length w • TypeAHeckeAlgebra.Tw v (cs) w),
    symmetrizerSum_def, map_sum, map_sum]
  simp only [map_smul, smul_finiteHeckeHom_Tw]

include hv in
private theorem map_eigen (i : Fin n) :
    f (d.T i * d.symmetrizerSum) = f ((t : k) • d.symmetrizerSum) ∧
    f (d.symmetrizerSum * d.T i) = f ((t : k) • d.symmetrizerSum) := by
  let C := parabolicEigenSum (q := v) (cs) Set.univ (v : S)
  have ha : (v : S) * v = ((v : S) - ↑v⁻¹) * (v : S) + 1 := by simp [sub_mul]
  have hl : TypeAHeckeAlgebra.T (n := n + 1) v i * C = (v : S) • C :=
    T_mul_parabolicEigenSum (cs) Set.univ ha (Set.mem_univ _)
  have hr : C * TypeAHeckeAlgebra.T (n := n + 1) v i = (v : S) • C :=
    parabolicEigenSum_mul_T (cs) Set.univ ha (Set.mem_univ _)
  have he : f ((t : k) • d.symmetrizerSum) = d.finiteHeckeHom f hv ((v : S) • (v : S) • C) := by
    rw [smul_smul, ← sq, hv, map_smul, map_smul, IsScalarTower.algebraMap_smul,
      finiteHeckeHom_parabolicEigenSum]
  constructor
  · have h := congrArg (d.finiteHeckeHom f hv)
      (by rw [smul_mul_assoc, hl] :
        ((v : S) • TypeAHeckeAlgebra.T (n := n + 1) v i) * C = (v : S) • (v : S) • C)
    simpa only [he, map_mul, finiteHeckeHom_smul_T, C, finiteHeckeHom_parabolicEigenSum] using h
  · have h := congrArg (d.finiteHeckeHom f hv)
      (by rw [mul_smul_comm, hr] :
        C * ((v : S) • TypeAHeckeAlgebra.T (n := n + 1) v i) = (v : S) • (v : S) • C)
    simpa only [he, map_mul, finiteHeckeHom_smul_T, C, finiteHeckeHom_parabolicEigenSum] using h

end Comparison

open scoped TensorProduct

-- Projection to the constant coefficient splits the scalar extension as a module map.
-- In particular the argument needs neither flatness of A nor invertibility of 2.
private theorem symmetrizerSum_eigen (i : Fin n) :
    (d.T i : A) * d.symmetrizerSum = (t : k) • d.symmetrizerSum ∧
    d.symmetrizerSum * d.T i = (t : k) • d.symmetrizerSum := by
  let S := QuadraticAlgebra k (t : k) 0
  let f : A →ₐ[k] S ⊗[k] A := Algebra.TensorProduct.includeRight
  have hsplit : SplitAlgebra k S := .of_map_one (QuadraticAlgebra.reₗ (t : k) 0) rfl
  have hf : Function.Injective f :=
    (TensorProduct.comm k A S).injective.comp (hsplit.tmul_one_injective A)
  have hs : (QuadraticAlgebra.omega : S) ^ 2 = algebraMap k S t := by
    simp [S, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hu : IsUnit (QuadraticAlgebra.omega : S) := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hs]
    exact t.isUnit.map _
  obtain ⟨hl, hr⟩ := d.map_eigen f (v := hu.unit) hs i
  exact ⟨hf hl, hf hr⟩

/-- The unscaled generator acts on the left of the full sum by `t`. -/
@[simp]
theorem T_mul_symmetrizerSum (i : Fin n) :
    (d.T i : A) * d.symmetrizerSum = (t : k) • d.symmetrizerSum :=
  (d.symmetrizerSum_eigen i).1

/-- The unscaled generator acts on the right of the full sum by `t`. -/
@[simp]
theorem symmetrizerSum_mul_T (i : Fin n) :
    d.symmetrizerSum * d.T i = (t : k) • d.symmetrizerSum :=
  (d.symmetrizerSum_eigen i).2

/-! ## The spherical projector -/

section Module

variable {M : Type*}

/-- On a common eigenvector, the finite product acts by the eigenvalue raised to its
Coxeter length, in the unscaled analogue of `TypeAHeckeAlgebra.Tw_smul_of_forall_T_smul_eq`. -/
theorem Tw_smul_of_forall_T_smul_eq [MulAction k M] [MulAction A M] [SMulCommClass A k M]
    {a : k} {x : M} (hx : ∀ i, (d.T i : A) • x = a • x) (w : W) :
    d.Tw w • x = a ^ (cs).length w • x := by
  obtain ⟨l, hl, rfl⟩ := (cs).exists_isReduced w
  rw [Tw_wordProd _ hl, hl.eq]
  rw [List.prod_smul, List.foldr_map]
  have step (i : Fin n) (j : ℕ) : (d.T i : A) • a ^ j • x = a ^ (j + 1) • x := by
    rw [smul_comm, hx, smul_smul, pow_succ]
  simpa only [pow_zero, one_smul, List.foldr_add_const, one_mul, zero_add] using
    (List.foldr_hom (fun j : ℕ ↦ a ^ j • x) (l := l) (init := 0)
      (g₁ := fun _ j ↦ j + 1) (g₂ := fun i y ↦ (d.T i : A) • y) step)

/-- The unnormalized sum acts on common eigenvectors by the length generating
function evaluated at the eigenvalue. -/
theorem symmetrizerSum_smul_of_forall_T_smul_eq [AddCommMonoid M] [Module k M] [Module A M]
    [SMulCommClass A k M] {a : k} {x : M}
    (hx : ∀ i, (d.T i : A) • x = a • x) :
    d.symmetrizerSum • x = (∑ w : W, a ^ (cs).length w) • x := by
  rw [symmetrizerSum_def, Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ ↦ d.Tw_smul_of_forall_T_smul_eq hx w

end Module

/-- A common right eigenvector for the crossings is a right eigenvector for each finite
product, with eigenvalue raised to the Coxeter length. -/
theorem mul_Tw_of_forall_mul_T_eq {a : k} {x : A}
    (hx : ∀ i, x * d.T i = a • x) (w : W) :
    x * d.Tw w = a ^ (cs).length w • x := by
  obtain ⟨l, hl, rfl⟩ := (cs).exists_isReduced w
  rw [Tw_wordProd _ hl, hl.eq, ← op_smul_eq_mul, MulOpposite.op_list_prod,
    ← Algebra.lsmul_apply k k A, map_list_prod, Module.End.list_prod_apply_eq_pow_smul (z := a)]
  · simp
  · simp only [List.forall_mem_map, List.mem_reverse, Algebra.lsmul_apply, op_smul_eq_mul, hx,
      implies_true]

/-- On a common right eigenvector the full sum acts by the length generating function. -/
theorem mul_symmetrizerSum_of_forall_mul_T_eq {a : k} {x : A}
    (hx : ∀ i, x * d.T i = a • x) :
    x * d.symmetrizerSum = (∑ w : W, a ^ (cs).length w) • x := by
  rw [symmetrizerSum_def, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ ↦ d.mul_Tw_of_forall_mul_T_eq hx w

/-- Quasi-idempotence holds even when the length generating function vanishes. -/
theorem symmetrizerSum_mul_self :
    d.symmetrizerSum * d.symmetrizerSum =
      (∑ w : W, (t : k) ^ (cs).length w) • d.symmetrizerSum := by
  rw [← smul_eq_mul]
  exact d.symmetrizerSum_smul_of_forall_T_smul_eq fun i ↦
    (smul_eq_mul ..).trans (d.T_mul_symmetrizerSum i)

variable (h : IsUnit (∑ w : Equiv.Perm (Fin (n + 1)),
  (t : k) ^ (permCoxeterSystem (n + 1)).length w))

/-- The spherical idempotent `e = W(t)⁻¹ ∑ T_w`. Over a field the unit condition is precisely
`W(t) ≠ 0`. No choice of a square root enters this normalization. -/
def sphericalIdempotent : A := (↑h.unit⁻¹ : k) • d.symmetrizerSum

theorem sphericalIdempotent_def :
    d.sphericalIdempotent h = (↑h.unit⁻¹ : k) • d.symmetrizerSum := (rfl)

/-- Each crossing acts on the left of the projector by `t`. -/
@[simp]
theorem T_mul_sphericalIdempotent (i : Fin n) :
    (d.T i : A) * d.sphericalIdempotent h = (t : k) • d.sphericalIdempotent h := by
  rw [sphericalIdempotent_def, mul_smul_comm, T_mul_symmetrizerSum, smul_comm]

/-- Each crossing acts on the right of the projector by `t`. -/
@[simp]
theorem sphericalIdempotent_mul_T (i : Fin n) :
    d.sphericalIdempotent h * d.T i = (t : k) • d.sphericalIdempotent h := by
  rw [sphericalIdempotent_def, smul_mul_assoc, symmetrizerSum_mul_T, smul_comm]

/-- On any compatible module the projector fixes precisely the simultaneous
`t`-eigenvectors of the finite generators. -/
theorem sphericalIdempotent_smul_eq_self_iff {M : Type*} [AddCommMonoid M] [Module k M]
    [Module A M] [IsScalarTower k A M] {x : M} :
    d.sphericalIdempotent h • x = x ↔ ∀ i, (d.T i : A) • x = (t : k) • x := by
  constructor
  · intro hx i
    calc
      (d.T i : A) • x = (d.T i : A) • d.sphericalIdempotent h • x := by rw [hx]
      _ = (t : k) • x := by rw [← mul_smul, T_mul_sphericalIdempotent, smul_assoc, hx]
  · intro hx
    rw [sphericalIdempotent_def, smul_assoc, d.symmetrizerSum_smul_of_forall_T_smul_eq hx,
      smul_smul, h.val_inv_mul, one_smul]

/-- Left multiplication by the projector selects the left `t`-eigenspace. -/
theorem sphericalIdempotent_mul_eq_self_iff {x : A} :
    d.sphericalIdempotent h * x = x ↔ ∀ i, (d.T i : A) * x = (t : k) • x := by
  simpa only [smul_eq_mul] using d.sphericalIdempotent_smul_eq_self_iff h (x := x)

/-- Right multiplication by the projector selects the right `t`-eigenspace. -/
theorem mul_sphericalIdempotent_eq_self_iff {x : A} :
    x * d.sphericalIdempotent h = x ↔ ∀ i, x * d.T i = (t : k) • x := by
  constructor
  · intro hx i
    calc
      x * d.T i = x * d.sphericalIdempotent h * d.T i := by rw [hx]
      _ = (t : k) • x := by rw [mul_assoc, sphericalIdempotent_mul_T, mul_smul_comm, hx]
  · intro hx
    rw [sphericalIdempotent_def, mul_smul_comm, d.mul_symmetrizerSum_of_forall_mul_T_eq hx,
      smul_smul, h.val_inv_mul, one_smul]

/-- The normalized sum is idempotent. -/
theorem isIdempotentElem_sphericalIdempotent : IsIdempotentElem (d.sphericalIdempotent h) :=
  (d.sphericalIdempotent_mul_eq_self_iff h).mpr (d.T_mul_sphericalIdempotent h)

@[simp]
theorem sphericalIdempotent_mul_self :
    d.sphericalIdempotent h * d.sphericalIdempotent h = d.sphericalIdempotent h :=
  (d.isIdempotentElem_sphericalIdempotent h).eq

/-- The spherical corner consists precisely of the simultaneous left and right
`t`-eigenvectors for the finite crossings. -/
theorem mem_corner_sphericalIdempotent_iff {x : A} :
    x ∈ Subsemigroup.corner (d.sphericalIdempotent h) ↔
      (∀ i, (d.T i : A) * x = (t : k) • x) ∧ (∀ i, x * d.T i = (t : k) • x) := by
  rw [Subsemigroup.mem_corner_iff (d.isIdempotentElem_sphericalIdempotent h),
    sphericalIdempotent_mul_eq_self_iff, mul_sphericalIdempotent_eq_self_iff]

/-- An algebra homomorphism respecting the finite generators preserves the spherical
idempotent. It need not preserve the rotation or the Laurent coordinates. -/
theorem map_sphericalIdempotent {B : Type*} [Semiring B] [Algebra k B] {q' : kˣ}
    (d' : CyclicData k B q' t n) (f : A →ₐ[k] B) (hf : ∀ i, f (d.T i) = d'.T i) :
    f (d.sphericalIdempotent h) = d'.sphericalIdempotent h := by
  simp only [sphericalIdempotent_def, symmetrizerSum_def, map_smul, map_sum,
    Tw_def, map_list_prod, List.map_map, Function.comp_def, hf]

end CyclicData

/-! ## The spherical algebra and its upper shears -/

variable (q t n) (h : IsUnit (∑ w : Equiv.Perm (Fin (n + 1)),
  (t : k) ^ (permCoxeterSystem (n + 1)).length w))

local notation "H" => DoubleAffineHeckeAlgebra k q t n
local notation "D" => generators q t n
local notation "he" => CyclicData.isIdempotentElem_sphericalIdempotent (D) h

/-- The spherical double affine Hecke algebra `e H e` on `n + 1` strands. Its unit is
the spherical idempotent by `IsIdempotentElem.Corner.val_one`, and
`IsIdempotentElem.compress` sends `x` to `e x e`. -/
abbrev Spherical := (he).Corner

variable (c : kˣ) (m l : ℤ)

/-- The upper shear fixes the spherical idempotent for every scalar normalization. -/
@[simp]
theorem upperShear_sphericalIdempotent :
    upperShear q t n c m ((D).sphericalIdempotent h) = (D).sphericalIdempotent h :=
  (D).map_sphericalIdempotent h (D) (upperShear q t n c m).toAlgHom
    (upperShear_T q t n c m)

/-- The upper shear restricted to the spherical algebra. -/
def sphericalUpperShear : Spherical q t n h ≃ₐ[k] Spherical q t n h :=
  (he).cornerAlgEquiv (he) (upperShear q t n c m)
    (upperShear_sphericalIdempotent q t n h c m)

/-- The ambient value of the restricted shear. -/
@[simp]
theorem val_sphericalUpperShear_apply (x : Spherical q t n h) :
    (sphericalUpperShear q t n h c m x).val = upperShear q t n c m x.val := by
  rw [sphericalUpperShear, IsIdempotentElem.val_cornerAlgEquiv_apply]

/-- The shear commutes with spherical compression. -/
@[simp]
theorem sphericalUpperShear_compress (x : H) :
    sphericalUpperShear q t n h c m ((he).compress x) =
      (he).compress (upperShear q t n c m x) := by
  rw [sphericalUpperShear, IsIdempotentElem.cornerAlgEquiv_compress]

/-- Upper shears fix the spherical compression of every Laurent color in the `X` variables.
In particular right upper shears in a first-column completion act trivially on these inputs. -/
theorem sphericalUpperShear_compress_eq_self_of_mem_adjoin {x : H}
    (hx : x ∈ Algebra.adjoin k
      (Set.range (fun p : Fin (n + 1) × ℤ ↦ (↑((D).X p.1 ^ p.2) : H)) ∪
       Set.range (fun p : Fin n × ℤ ↦ (↑((D).T p.1 ^ p.2) : H)))) :
    sphericalUpperShear q t n h c m ((he).compress x) = (he).compress x := by
  rw [sphericalUpperShear_compress, upperShear_eq_self_of_mem_adjoin q t n c m hx]

/-- Shear parameters add on the corner. -/
theorem sphericalUpperShear_add :
    sphericalUpperShear q t n h c (m + l) =
      sphericalUpperShear q t n h c m * sphericalUpperShear q t n h c l := by
  ext x
  apply Subtype.ext
  simp only [val_sphericalUpperShear_apply, upperShear_add, AlgEquiv.mul_apply]

/-- The zero shear is the identity on the corner. -/
@[simp]
theorem sphericalUpperShear_zero : sphericalUpperShear q t n h c 0 = 1 := by
  ext x
  apply Subtype.ext
  simp

/-- The opposite parameter gives the inverse action on the corner. -/
@[simp]
theorem sphericalUpperShear_inv :
    (sphericalUpperShear q t n h c m)⁻¹ = sphericalUpperShear q t n h c (-m) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← sphericalUpperShear_add, add_neg_cancel, sphericalUpperShear_zero]

/-- The inverse spherical equivalence negates the parameter. -/
@[simp]
theorem sphericalUpperShear_symm :
    (sphericalUpperShear q t n h c m).symm = sphericalUpperShear q t n h c (-m) := by
  rw [← AlgEquiv.aut_inv, sphericalUpperShear_inv]

/-- Integral powers of the restricted shear multiply its parameter, as in
`DoubleAffineHeckeAlgebra.upperShear_zpow`. -/
@[simp]
theorem sphericalUpperShear_zpow :
    sphericalUpperShear q t n h c m ^ l = sphericalUpperShear q t n h c (l * m) := by
  let f : Multiplicative ℤ →* (Spherical q t n h ≃ₐ[k] Spherical q t n h) :=
    { toFun := fun a ↦ sphericalUpperShear q t n h c a.toAdd
      map_one' := sphericalUpperShear_zero q t n h c
      map_mul' := fun a b ↦ sphericalUpperShear_add q t n h c a.toAdd b.toAdd }
  simpa [f] using (map_zpow f (Multiplicative.ofAdd m) l).symm

end TauCeti.DoubleAffineHeckeAlgebra
