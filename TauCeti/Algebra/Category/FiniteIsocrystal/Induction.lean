/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Category.FiniteIsocrystal.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.Algebra.Equiv
import TauCeti.Algebra.Ring.Hom
import TauCeti.Data.Fin.Mk
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.Logic.Function.Iterate

/-!
# Pull and induction of finite isocrystals along a power of Frobenius

Let `σ` be an automorphism of a field `L` and let `σ'` be an automorphism with `σ' = σ ^ f`. A
finite isocrystal `(D, Φ)` over `(L, σ)` gives the finite isocrystal `(D, Φ ^ f)` over `(L, σ')`,
its *pull*. In the other direction, a finite isocrystal `(D', Φ')` over `(L, σ')` gives its
*induction* to `(L, σ)`: the sum of `f` copies of `D'`, where `a ∈ L` acts on the `i`-th copy as
`σ⁻ⁱ a`, with the Frobenius moving the `i`-th copy to the `(i + 1)`-th and the last copy to the
first by `Φ'`. For `f > 0`, induction is both the right and the left adjoint of pull: finite cyclic
induction agrees with coinduction, with no division by `f`.

The motivating case is a nonarchimedean local field `E` with an unramified extension `E'` of
degree `f`. The completions of their maximal unramified extensions agree, and the arithmetic
Frobenius of `E'` is `σ ^ f` for the arithmetic Frobenius `σ` of `E`. So pull and induction are
the coefficient extension and induction of finite isocrystals along `E'/E`. Pull preserves the
rank, and sends the rank-one block `D(s, 1)` to `D(s * f, 1)`. Induction multiplies the rank by
`f`, and sends the standard block `D(s, r)` over `E'` to the standard block `D(s, r * f)` over `E`.
The two adjunctions are the isocrystal side of the two trace adjunctions of the finite étale map
between the Fargues–Fontaine curves of `E'` and `E`.

## Main definitions

* `TauCeti.FiniteIsocrystal.pull`: the functor `(D, Φ) ↦ (D, Φ ^ f)`.
* `TauCeti.FiniteIsocrystal.IndSpace`: `f` copies of an `L`-vector space, with `L` acting on the
  `i`-th copy through `σ⁻ⁱ`, and its basis `TauCeti.FiniteIsocrystal.IndSpace.basis`.
* `TauCeti.FiniteIsocrystal.indFrobenius`: the cyclic Frobenius of the induction.
* `TauCeti.FiniteIsocrystal.ind`: the induction functor.
* `TauCeti.FiniteIsocrystal.pullIndAdjunction`: pull is left adjoint to induction.
* `TauCeti.FiniteIsocrystal.indPullAdjunction`: induction is left adjoint to pull.
* `TauCeti.FiniteIsocrystal.indStandardBlockEquiv`: coordinates on the induction of `D(s, r)`.

## Main results

* `TauCeti.FiniteIsocrystal.finrank_pull` and `TauCeti.FiniteIsocrystal.finrank_ind`: pull
  preserves the rank and induction multiplies it by `f`.
* `TauCeti.FiniteIsocrystal.hasNewtonSlopes_pull` and
  `TauCeti.FiniteIsocrystal.hasNewtonSlopes_ind`: if `σ` fixes `π`, pull multiplies Newton slopes
  by `f`, and induction divides them by `f` and repeats each of them `f` times.
* `TauCeti.FiniteIsocrystal.pullIndAdjunction_unit_app_comp_indPullAdjunction_counit_app`: the
  composite `D ⟶ ind (pull D) ⟶ D` is multiplication by `f`.
* `TauCeti.FiniteIsocrystal.indStandardBlockEquiv_indFrobenius`: the induction of `D(s, r)` is
  `D(s, r * f)`.
* `TauCeti.standardBlockFrobenius_one_iterate` (in
  `TauCeti.RingTheory.Isocrystal.StandardBlock`): the pull of `D(s, 1)` is `D(s * f, 1)`. The pull
  of `D(s, r)` is in `TauCeti.Algebra.Category.FiniteIsocrystal.StandardBlock.Pull`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, after Proposition 8.2.8.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), proof of Theorem 13.5.7.
-/

public section

open CategoryTheory Function

universe u

namespace TauCeti.FiniteIsocrystal

variable {E E' L : Type*} [CommRing E] [CommRing E'] [Field L] [Algebra E L] [Algebra E' L]
  {σ : L ≃ₐ[E] L} {σ' : L ≃ₐ[E'] L} {f : ℕ}

/-! ### Pull -/

section Pull

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f)

/-- The `f`-th power of the Frobenius of `D`, as a `σ'`-semilinear map. -/
def pullFrobenius (D : FiniteIsocrystal.{u} σ) : D →ₛₗ[(σ' : L →+* L)] D where
  toFun := D.frobenius^[f]
  map_add' := iterate_map_add D.frobenius f
  map_smul' a x := by
    rw [frobenius_iterate_smul, apply_eq_iterate_of_eq_pow hσ, RingHom.coe_coe]

@[simp]
theorem pullFrobenius_apply (D : FiniteIsocrystal.{u} σ) (x : D) :
    pullFrobenius hσ D x = D.frobenius^[f] x := (rfl)

theorem pullFrobenius_bijective (D : FiniteIsocrystal.{u} σ) :
    Bijective (pullFrobenius hσ D) :=
  D.frobenius_bijective.iterate f

/-- A morphism of finite isocrystals intertwines the `f`-th powers of the Frobenii. -/
theorem hom_pullFrobenius {D₁ D₂ : FiniteIsocrystal.{u} σ} (φ : D₁ ⟶ D₂) (x : D₁) :
    φ.hom (pullFrobenius hσ D₁ x) = pullFrobenius hσ D₂ (φ.hom x) :=
  Semiconj.iterate_right φ.hom_frobenius f x

/-- The pull of finite isocrystals along `σ' = σ ^ f`: it sends `(D, Φ)` to `(D, Φ ^ f)` and is
the identity on underlying linear maps. -/
abbrev pull : FiniteIsocrystal.{u} σ ⥤ FiniteIsocrystal.{u} σ' where
  obj D := of σ' D (pullFrobenius hσ D) (pullFrobenius_bijective hσ D)
  map φ := ofHom φ.hom (hom_pullFrobenius hσ φ)

theorem pull_obj_frobenius (D : FiniteIsocrystal.{u} σ) (x : D) :
    ((pull hσ).obj D).frobenius x = D.frobenius^[f] x := (rfl)

/-- The `n`-th iterate of the Frobenius of the pull is the `f * n`-th iterate of the Frobenius. -/
@[simp]
theorem pull_obj_frobenius_iterate (D : FiniteIsocrystal.{u} σ) (n : ℕ) (x : D) :
    ((pull hσ).obj D).frobenius^[n] x = D.frobenius^[f * n] x :=
  congrFun (Function.iterate_mul (D.frobenius : D → D) f n).symm x

@[simp]
theorem pull_map_hom {D₁ D₂ : FiniteIsocrystal.{u} σ} (φ : D₁ ⟶ D₂) :
    ((pull hσ).map φ).hom = φ.hom := (rfl)

instance : (pull hσ : FiniteIsocrystal.{u} σ ⥤ FiniteIsocrystal.{u} σ').Additive where
  map_add := (rfl)

/-- Pull preserves the rank. -/
theorem finrank_pull (D : FiniteIsocrystal.{u} σ) :
    Module.finrank L ((pull hσ).obj D) = Module.finrank L D := (rfl)

end Pull

/-! ### The space of the induction -/

/-- `f` copies of `V`, with `a ∈ L` acting on the `i`-th copy as `σ⁻ⁱ a`. This is the underlying
`L`-vector space of the induction of an isocrystal along `σ ^ f`.

It is a structure rather than `Fin f → V` itself, because the twisted scalar action is a second
`L`-module structure on the same functions. -/
structure IndSpace (σ : L ≃ₐ[E] L) (f : ℕ) (V : Type*) where
  /-- The element with the given copies. -/
  mk ::
  /-- The copies of an element. -/
  toFun : Fin f → V

namespace IndSpace

variable {V W : Type*}

instance : FunLike (IndSpace σ f V) (Fin f) V where
  coe := toFun
  coe_injective y z h := by cases y; cases z; congr

@[simp]
theorem mk_apply (y : Fin f → V) (i : Fin f) : mk (σ := σ) y i = y i := (rfl)

@[simp]
theorem toFun_eq_coe (y : IndSpace σ f V) : y.toFun = ⇑y := (rfl)

@[ext]
theorem ext {y z : IndSpace σ f V} (h : ∀ i, y i = z i) : y = z := DFunLike.ext _ _ h

/-- `IndSpace σ f V` is `Fin f → V` as a set. -/
def equivFun : IndSpace σ f V ≃ (Fin f → V) where
  toFun y := y
  invFun := mk
  left_inv _ := (rfl)
  right_inv _ := (rfl)

@[simp]
theorem equivFun_apply (y : IndSpace σ f V) : equivFun y = ⇑y := (rfl)

@[simp]
theorem equivFun_symm_apply (y : Fin f → V) : equivFun.symm y = mk (σ := σ) y := (rfl)

variable [AddCommGroup V] [AddCommGroup W]

instance : AddCommGroup (IndSpace σ f V) := equivFun.addCommGroup

@[simp] theorem zero_apply (i : Fin f) : (0 : IndSpace σ f V) i = 0 := (rfl)

@[simp] theorem add_apply (y z : IndSpace σ f V) (i : Fin f) : (y + z) i = y i + z i := (rfl)

@[simp] theorem neg_apply (y : IndSpace σ f V) (i : Fin f) : (-y) i = -y i := (rfl)

@[simp] theorem sub_apply (y z : IndSpace σ f V) (i : Fin f) : (y - z) i = y i - z i := (rfl)

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (y : ι → IndSpace σ f V) (i : Fin f) :
    (∑ k ∈ s, y k) i = ∑ k ∈ s, y k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => simp [Finset.sum_insert hk, ih]

/-- The element of `IndSpace σ f V` with `v` in the copy of index `i` and zero elsewhere. -/
def single (i : Fin f) (v : V) : IndSpace σ f V := mk (Pi.single i v)

@[simp]
theorem single_apply (i j : Fin f) (v : V) :
    (single i v : IndSpace σ f V) j = Pi.single (M := fun _ => V) i v j := (rfl)

@[simp]
theorem single_add (i : Fin f) (v w : V) :
    (single i (v + w) : IndSpace σ f V) = single i v + single i w :=
  ext fun j => by simp [Pi.single_add]

/-- Every element is the sum of its copies. -/
theorem sum_single (y : IndSpace σ f V) : ∑ i, single i (y i) = y := by
  ext j
  simp [Pi.single_apply]

variable [Module L V] [Module L W]

instance : SMul L (IndSpace σ f V) where
  smul a y := mk fun i => σ.symm^[i] a • y i

@[simp]
theorem smul_apply (a : L) (y : IndSpace σ f V) (i : Fin f) : (a • y) i = σ.symm^[i] a • y i :=
  (rfl)

instance : Module L (IndSpace σ f V) where
  one_smul y := ext fun i => by simp [iterate_map_one]
  mul_smul a b y := ext fun i => by simp [iterate_map_mul, mul_smul]
  smul_zero a := ext fun i => by simp
  smul_add a y z := ext fun i => by simp
  add_smul a b y := ext fun i => by simp [iterate_map_add, add_smul]
  zero_smul y := ext fun i => by simp [iterate_map_zero]

/-- The inclusion of `V` as the copy of index `i` is `σ ^ i`-semilinear. -/
theorem single_smul (i : Fin f) (a : L) (v : V) :
    (single i (a • v) : IndSpace σ f V) = σ^[i] a • single i v := by
  ext j
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- The projection onto the copy of index `0`, an `L`-linear map. -/
private def proj₀ [NeZero f] : IndSpace σ f V →ₗ[L] V where
  toFun y := y 0
  map_add' _ _ := (rfl)
  map_smul' a y := by simp

@[simp]
private theorem proj₀_apply [NeZero f] (y : IndSpace σ f V) : proj₀ y = y 0 := (rfl)

/-- The inclusion of the copy of index `0`, an `L`-linear map. -/
private def single₀ [NeZero f] : V →ₗ[L] IndSpace σ f V where
  toFun v := single 0 v
  map_add' := single_add 0
  map_smul' a v := by simp [single_smul]

@[simp]
private theorem single₀_apply [NeZero f] (v : V) : (single₀ v : IndSpace σ f V) = single 0 v :=
  (rfl)

/-- An `L`-linear map `V → W` applied to every copy. -/
def map (g : V →ₗ[L] W) : IndSpace σ f V →ₗ[L] IndSpace σ f W where
  toFun y := mk fun i => g (y i)
  map_add' _ _ := ext fun _ => by simp
  map_smul' _ _ := ext fun _ => by simp

@[simp]
theorem map_apply (g : V →ₗ[L] W) (y : IndSpace σ f V) (i : Fin f) :
    map g y i = g (y i) := (rfl)

@[simp]
theorem map_single (g : V →ₗ[L] W) (i : Fin f) (v : V) :
    map g (single i v : IndSpace σ f V) = single i (g v) :=
  ext fun j => by
    simp only [map_apply, single_apply]
    exact Pi.apply_single (fun _ => g) (fun _ => map_zero g) i v j

end IndSpace

/-! ### Bases and rank of the space of the induction -/

namespace IndSpace

variable {V : Type*} [AddCommGroup V] [Module L V] {ι : Type*} [Finite ι]

/-- With a basis `b` of `V`, the coordinates of an element of `IndSpace σ f V`: the coordinate at
`(i, k)` is `σ ^ i` of the `k`-th `b`-coordinate of the copy of index `i`. -/
private noncomputable def coordEquiv (b : Module.Basis ι L V) :
    IndSpace σ f V ≃ₗ[L] (Fin f × ι → L) where
  toFun y p := σ^[p.1] (b.equivFun (y p.1) p.2)
  invFun z := mk fun i => b.equivFun.symm fun k => σ.symm^[i] (z (i, k))
  map_add' y z := funext fun p => by simp [iterate_map_add]
  map_smul' a y := funext fun p => by
    simp [iterate_map_mul]
  left_inv y := ext fun i => by
    simp only [mk_apply, AlgEquiv.iterate_symm_apply_iterate_apply]
    exact b.equivFun.symm_apply_apply (y i)
  right_inv z := funext fun p => by simp

/-- The basis `(i, k) ↦ single i (b k)` of `IndSpace σ f V` given by a basis `b` of `V`. -/
noncomputable def basis (b : Module.Basis ι L V) : Module.Basis (Fin f × ι) L (IndSpace σ f V) :=
  .ofEquivFun (coordEquiv b)

@[simp]
theorem basis_repr_apply (b : Module.Basis ι L V) (y : IndSpace σ f V) (i : Fin f) (k : ι) :
    (basis (σ := σ) b).repr y (i, k) = σ^[i] (b.repr (y i) k) := (rfl)

@[simp]
theorem basis_apply (b : Module.Basis ι L V) (i : Fin f) (k : ι) :
    basis (σ := σ) b (i, k) = single i (b k) := by
  classical
  refine (basis (σ := σ) b).repr.injective (Finsupp.ext fun p => ?_)
  obtain ⟨j, l⟩ := p
  rw [Module.Basis.repr_self, basis_repr_apply, Finsupp.single_apply, single_apply,
    Pi.single_apply]
  rcases eq_or_ne j i with rfl | hj
  · simp only [↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, true_and]
    split_ifs <;> simp [iterate_map_one, iterate_map_zero]
  · simp [hj, iterate_map_zero]

instance [Module.Finite L V] : Module.Finite L (IndSpace σ f V) :=
  .of_basis (basis (σ := σ) (Module.finBasis L V))

/-- The space of the induction has `f` times the rank of `V`. -/
theorem finrank_eq [Module.Finite L V] :
    Module.finrank L (IndSpace σ f V) = f * Module.finrank L V := by
  rw [Module.finrank_eq_card_basis (basis (σ := σ) (f := f) (Module.finBasis L V)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end IndSpace

/-! ### The Frobenius of the induction -/

section Ind

variable {V : Type*} [AddCommGroup V] [Module L V] {τ : L →+* L} (hτ : τ = (σ : L →+* L) ^ f)

/-- The Frobenius of the induction of `(V, Φ')` along `σ' = σ ^ f`: it moves the copy of index
`j` to the copy of index `j + 1` and the last copy to the first one by `Φ'`. -/
def indFrobenius (Φ' : V →ₛₗ[τ] V) :
    IndSpace σ f V →ₛₗ[(σ : L →+* L)] IndSpace σ f V where
  toFun y := IndSpace.mk fun i => if ((finRotate f).symm i : ℕ) + 1 = f
    then Φ' (y ((finRotate f).symm i)) else y ((finRotate f).symm i)
  map_add' y z := IndSpace.ext fun i => by
    simp only [IndSpace.mk_apply, IndSpace.add_apply]
    split_ifs <;> simp
  map_smul' a y := IndSpace.ext fun i => by
    obtain ⟨j, rfl⟩ := (finRotate f).surjective i
    simp only [IndSpace.mk_apply, Equiv.symm_apply_apply, IndSpace.smul_apply, RingHom.coe_coe]
    split_ifs with h
    · have hfj : f - j = 1 := by omega
      rw [Fin.coe_finRotate_eq_ite, ite_eq_left h, map_smulₛₗ, apply_eq_iterate_of_eq_pow hτ,
        RingHom.coe_coe, LeftInverse.iterate_iterate_of_ge (fun x => σ.apply_symm_apply x)
          j.isLt.le, hfj, iterate_one, iterate_zero_apply]
    · rw [Fin.coe_finRotate_of_add_one_lt (by omega), iterate_succ_apply, σ.symm_apply_apply]

/-- The copy of index `i` of the induced Frobenius is the copy of the preceding index
`(finRotate f).symm i`, with `Φ'` applied when that index is the last one. -/
theorem indFrobenius_apply (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V) (i : Fin f) :
    indFrobenius hτ Φ' y i = if ((finRotate f).symm i : ℕ) + 1 = f
      then Φ' (y ((finRotate f).symm i)) else y ((finRotate f).symm i) := (rfl)

/-- The induced Frobenius sends the copy of index `j` to the copy of index `j + 1`, applying `Φ'`
at the wraparound `j + 1 = f`. -/
theorem indFrobenius_apply_finRotate (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V)
    (j : Fin f) :
    indFrobenius hτ Φ' y (finRotate f j) = if (j : ℕ) + 1 = f then Φ' (y j) else y j := by
  simp only [indFrobenius, LinearMap.coe_mk, AddHom.coe_mk, IndSpace.mk_apply,
    Equiv.symm_apply_apply]

/-- The induced Frobenius on an element supported in the copy of index `j`. -/
@[simp]
theorem indFrobenius_single (Φ' : V →ₛₗ[τ] V)
    (j : Fin f) (v : V) :
    indFrobenius hτ Φ' (IndSpace.single j v) =
      IndSpace.single (finRotate f j) (if (j : ℕ) + 1 = f then Φ' v else v) := by
  ext i
  obtain ⟨i, rfl⟩ := (finRotate f).surjective i
  rw [indFrobenius_apply_finRotate]
  rcases eq_or_ne i j with rfl | h
  · split_ifs <;> simp
  · split_ifs <;> simp [h]

/-- The Frobenius of the induction is bijective when `Φ'` is. -/
theorem indFrobenius_bijective {Φ' : V →ₛₗ[τ] V}
    (hΦ' : Bijective Φ') : Bijective (indFrobenius hτ Φ') := by
  refine ⟨fun y z h => IndSpace.ext fun j => ?_, fun w => ?_⟩
  · have hj := DFunLike.congr_fun h (finRotate f j)
    simp only [indFrobenius_apply_finRotate] at hj
    split_ifs at hj
    exacts [hΦ'.injective hj, hj]
  · choose g hg using hΦ'.surjective
    refine ⟨IndSpace.mk fun j => if (j : ℕ) + 1 = f then g (w (finRotate f j))
      else w (finRotate f j), IndSpace.ext fun i => ?_⟩
    obtain ⟨j, rfl⟩ := (finRotate f).surjective i
    rw [indFrobenius_apply_finRotate]
    split_ifs with h <;> simp [h, hg]

/-- Applying an intertwining linear map to every copy intertwines the induced Frobenii. -/
theorem map_indFrobenius {W : Type*} [AddCommGroup W] [Module L W]
    {Φ₁ : V →ₛₗ[τ] V} {Φ₂ : W →ₛₗ[τ] W} {g : V →ₗ[L] W}
    (hg : ∀ v, g (Φ₁ v) = Φ₂ (g v)) (y : IndSpace σ f V) :
    IndSpace.map g (indFrobenius hτ Φ₁ y) = indFrobenius hτ Φ₂ (IndSpace.map g y) := by
  ext i
  obtain ⟨j, rfl⟩ := (finRotate f).surjective i
  simp only [IndSpace.map_apply, indFrobenius_apply_finRotate]
  split_ifs <;> simp [hg]

/-- The `i`-th iterate of the induced Frobenius moves the copy of index `0` to the copy of
index `i`. -/
theorem indFrobenius_iterate_single_zero [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (v : V) (i : Fin f) :
    (indFrobenius hτ Φ')^[i] (IndSpace.single 0 v) = IndSpace.single i v := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), indFrobenius_single, Fin.finRotate_mk hk]
    simp [hk.ne]

/-- The copy of index `i` of the `i`-th iterate of the induced Frobenius is the copy of
index `0`. -/
theorem indFrobenius_iterate_apply_self [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V) (i : Fin f) :
    (indFrobenius hτ Φ')^[i] y i = y 0 := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := indFrobenius_apply_finRotate hτ Φ' ((indFrobenius hτ Φ')^[k] y) ⟨k, by omega⟩
    simp only [Fin.finRotate_mk hk, hk.ne, ↓reduceIte] at h
    rw [iterate_succ_apply', h, ih]

/-- The `f`-th iterate of the induced Frobenius acts on the copy of index `0` by `Φ'`. -/
theorem indFrobenius_iterate_degree_apply_zero [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V) :
    (indFrobenius hτ Φ')^[f] y 0 = Φ' (y 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
  have h := indFrobenius_apply_finRotate hτ Φ' ((indFrobenius hτ Φ')^[n] y) ⟨n, by omega⟩
  simp only [finRotate_last', Fin.zero_eta, ↓reduceIte] at h
  rw [iterate_succ_apply', h]
  exact congrArg Φ' (indFrobenius_iterate_apply_self hτ Φ' y ⟨n, by omega⟩)

/-- The `f`-th iterate of the induced Frobenius maps the copy of index `0` to itself by `Φ'`. -/
theorem indFrobenius_iterate_degree_single_zero [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (v : V) :
    (indFrobenius hτ Φ')^[f] (IndSpace.single 0 v) = IndSpace.single 0 (Φ' v) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
  rw [iterate_succ_apply', indFrobenius_iterate_single_zero _ _ _ ⟨n, by omega⟩,
    indFrobenius_single, finRotate_last']
  simp

/-- The `f * n`-th iterate of the induced Frobenius maps every copy to itself by `Φ' ^ n`. -/
@[simp]
theorem indFrobenius_iterate_degree_mul_single (Φ' : V →ₛₗ[τ] V) (n : ℕ) (i : Fin f)
    (v : V) :
    (indFrobenius hτ Φ')^[f * n] (IndSpace.single i v) = IndSpace.single i (Φ'^[n] v) := by
  have : NeZero f := i.neZero
  have h : Semiconj (IndSpace.single (σ := σ) (0 : Fin f)) Φ' (indFrobenius hτ Φ')^[f] :=
    fun v => (indFrobenius_iterate_degree_single_zero hτ Φ' v).symm
  rw [← indFrobenius_iterate_single_zero hτ Φ' v i,
    (Function.Commute.iterate_iterate_self (indFrobenius hτ Φ') (f * n) i).eq, iterate_mul,
    ← (h.iterate_right n).eq v, indFrobenius_iterate_single_zero]

/-- If `σ` fixes `π` and `Φ'` has Newton slopes `s`, then the induced Frobenius has the Newton
slopes `s k / f`, each repeated for the `f` copies. -/
theorem hasNewtonSlopes_indFrobenius [NeZero f] {ι : Type*} [Finite ι] {π : L} (hσπ : σ π = π)
    {s : ι → ℚ} {Φ' : V →ₛₗ[τ] V} (h : Φ'.HasNewtonSlopes π s) :
    (indFrobenius hτ Φ').HasNewtonSlopes π fun p : Fin f × ι => s p.2 / f := by
  obtain ⟨e, n, a, hn, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.1 h
  refine LinearMap.hasNewtonSlopes_iff.2 ⟨IndSpace.basis e, f * n, fun p => a p.2,
    Nat.mul_pos (NeZero.pos f) hn, fun p => ?_, fun ⟨i, k⟩ => ?_⟩
  · have hf : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne f)
    rw [ha, Nat.cast_mul]
    field_simp
  · have hfix : σ (π ^ a k) = π ^ a k := by rw [map_zpow₀, hσπ]
    rw [IndSpace.basis_apply, indFrobenius_iterate_degree_mul_single, he, IndSpace.single_smul,
      iterate_fixed hfix]

end Ind

/-! ### The induction functor -/

section IndFunctor

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f)

/-- The induction of finite isocrystals along `σ' = σ ^ f`: it sends `(D', Φ')` to `f` copies of
`D'`, the `i`-th copy with `L` acting through `σ⁻ⁱ`, with the Frobenius `indFrobenius`. -/
abbrev ind : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ where
  obj D' := of σ (IndSpace σ f D') (indFrobenius hσ D'.frobenius)
    (indFrobenius_bijective hσ D'.frobenius_bijective)
  map φ := ofHom (IndSpace.map φ.hom) (map_indFrobenius hσ φ.hom_frobenius)

@[simp]
theorem ind_obj_frobenius (D' : FiniteIsocrystal.{u} σ') (y : IndSpace σ f D') :
    ((ind hσ).obj D').frobenius y = indFrobenius hσ D'.frobenius y := (rfl)

/-- Induction multiplies the rank by `f`. -/
theorem finrank_ind (D' : FiniteIsocrystal.{u} σ') :
    Module.finrank L ((ind hσ).obj D') = f * Module.finrank L D' :=
  IndSpace.finrank_eq

@[simp]
theorem ind_map_hom {D'₁ D'₂ : FiniteIsocrystal.{u} σ'} (φ : D'₁ ⟶ D'₂) :
    ((ind hσ).map φ).hom = IndSpace.map φ.hom := (rfl)

instance : (ind hσ : FiniteIsocrystal.{u} σ' ⥤ FiniteIsocrystal.{u} σ).Additive where
  map_add := hom_ext <| LinearMap.ext fun _ => IndSpace.ext fun _ => (rfl)

end IndFunctor

/-! ### Newton slopes -/

section NewtonSlopes

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f) {π : L} (hσπ : σ π = π) {ι : Type*} {s : ι → ℚ}

include hσπ

/-- **Pull multiplies Newton slopes by `f`**, if `σ` fixes `π`. -/
theorem hasNewtonSlopes_pull {D : FiniteIsocrystal.{u} σ} (h : D.frobenius.HasNewtonSlopes π s) :
    ((pull hσ).obj D).frobenius.HasNewtonSlopes π fun i => f * s i := by
  have hf : ((σ : L →+* L) : L → L)^[f] = (σ' : L →+* L) :=
    funext fun a => (apply_eq_iterate_of_eq_pow hσ a).symm
  have hpull : ((pull hσ).obj D).frobenius = D.frobenius.semilinearIterate hf :=
    LinearMap.ext fun x => by rw [pull_obj_frobenius, LinearMap.semilinearIterate_apply]
  rw [hpull]
  exact h.semilinearIterate (by rwa [RingHom.coe_coe]) hf

/-- **Induction divides Newton slopes by `f`**, if `σ` fixes `π`. Each slope of `D'` occurs once for
each of the `f` copies of `D'`. -/
theorem hasNewtonSlopes_ind {D' : FiniteIsocrystal.{u} σ'}
    (h : D'.frobenius.HasNewtonSlopes π s) :
    ((ind hσ).obj D').frobenius.HasNewtonSlopes π fun p : Fin f × ι => s p.2 / f := by
  obtain ⟨e, -⟩ := LinearMap.hasNewtonSlopes_iff.1 h
  have : Finite ι := Module.Finite.finite_basis e
  rcases eq_or_ne f 0 with rfl | hf
  · exact LinearMap.hasNewtonSlopes_iff.2 ⟨IndSpace.basis e, 1, 0, one_pos,
      fun p => p.1.elim0, fun p => p.1.elim0⟩
  have : NeZero f := ⟨hf⟩
  exact hasNewtonSlopes_indFrobenius hσ hσπ h

end NewtonSlopes

/-! ### Induction of standard blocks -/

section StandardBlock

variable {ρ : L ≃+* L} (hρ : (ρ : L →+* L) = (σ : L →+* L) ^ f) (π : L) (s : ℤ) (r : ℕ)

/-- The coordinates of the induction of `D(s, r)`: the coordinate `k` of the copy of index `i` is
sent to position `i + f * k` and twisted by `σ ^ i`. -/
noncomputable def indStandardBlockEquiv : IndSpace σ f (Fin r → L) ≃ₗ[L] (Fin (r * f) → L) :=
  (IndSpace.basis (Pi.basisFun L (Fin r))).equivFun.trans
    (LinearEquiv.funCongrLeft L L (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)))

@[simp]
theorem indStandardBlockEquiv_apply (y : IndSpace σ f (Fin r → L)) (k : Fin r) (i : Fin f) :
    indStandardBlockEquiv (σ := σ) r y (finProdFinEquiv (k, i)) = σ^[i] (y i k) := by
  simp [indStandardBlockEquiv, LinearEquiv.funCongrLeft_apply]

@[simp]
theorem indStandardBlockEquiv_symm_apply (z : Fin (r * f) → L) (i : Fin f) (k : Fin r) :
    (indStandardBlockEquiv (σ := σ) r).symm z i k = σ.symm^[i] (z (finProdFinEquiv (k, i))) := by
  obtain ⟨y, rfl⟩ := (indStandardBlockEquiv (σ := σ) r).surjective z
  rw [LinearEquiv.symm_apply_apply, indStandardBlockEquiv_apply,
    AlgEquiv.iterate_symm_apply_iterate_apply]

/-- **The induction of a standard block.** `indStandardBlockEquiv` intertwines the Frobenius of
the induction of `D(s, r)` along `ρ = σ ^ f` with the Frobenius of `D(s, r * f)`. -/
theorem indStandardBlockEquiv_indFrobenius (y : IndSpace σ f (Fin r → L)) :
    indStandardBlockEquiv r (indFrobenius hρ (standardBlockFrobenius ρ π s r) y) =
      standardBlockFrobenius σ.toRingEquiv π s (r * f) (indStandardBlockEquiv r y) := by
  ext m
  obtain ⟨m, rfl⟩ := (finRotate _).surjective m
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective m
  rw [standardBlockFrobenius_apply_finRotate, Fin.finRotate_finProdFinEquiv,
    indStandardBlockEquiv_apply, indStandardBlockEquiv_apply, indFrobenius_apply_finRotate,
    finProdFinEquiv_apply_val, Fin.coe_finRotate_eq_ite, AlgEquiv.coe_toRingEquiv]
  have hk := k.isLt
  have hle : f * k + f ≤ r * f := by
    rw [← Nat.mul_succ, Nat.mul_comm r f]; exact Nat.mul_le_mul_left f hk
  by_cases hj1 : (j : ℕ) + 1 = f
  · have hsucc : (j : ℕ) + f * k + 1 = f * (k + 1) := by rw [Nat.mul_succ]; omega
    have hcond : (j : ℕ) + f * k + 1 = r * f ↔ (k : ℕ) + 1 = r := by
      rw [Nat.mul_comm r f, hsucc]
      exact Nat.mul_left_cancel_iff (by omega)
    simp only [hj1, ↓reduceIte, iterate_zero_apply, standardBlockFrobenius_apply_finRotate, hcond]
    rw [← RingHom.coe_coe ρ, apply_eq_iterate_of_eq_pow hρ, RingHom.coe_coe,
      ← iterate_succ_apply' σ, Nat.succ_eq_add_one, hj1]
  · have hne : (j : ℕ) + f * k + 1 ≠ r * f := by omega
    simp only [hj1, ↓reduceIte, iterate_succ_apply', hne, one_mul]

end StandardBlock

/-! ### The adjunctions -/

section Adjunction

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f) [NeZero f]

/-- The map `D → ind D'` adjoint to a morphism `g : pull D ⟶ D'`: its copy of index `i` is
`g ∘ Φ⁻ⁱ`. -/
private noncomputable def toInd {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : (pull hσ).obj D ⟶ D') : D →ₗ[L] IndSpace σ f D' where
  toFun x := IndSpace.mk fun i => g.hom (D.frobeniusEquiv.symm^[i] x)
  map_add' x y := IndSpace.ext fun i => by
    simp only [IndSpace.mk_apply, iterate_map_add, IndSpace.add_apply]
    exact g.hom.map_add _ _
  map_smul' a x := IndSpace.ext fun i => by
    simp only [IndSpace.mk_apply, frobeniusEquiv_symm_iterate_smul, IndSpace.smul_apply,
      RingHom.id_apply]
    exact g.hom.map_smul _ _

omit [NeZero f] in
private theorem toInd_apply {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : (pull hσ).obj D ⟶ D') (x : D) (i : Fin f) :
    toInd hσ g x i = g.hom (D.frobeniusEquiv.symm^[i] x) := (rfl)

omit [NeZero f] in
private theorem toInd_frobenius {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : (pull hσ).obj D ⟶ D') (x : D) :
    toInd hσ g (D.frobenius x) = indFrobenius hσ D'.frobenius (toInd hσ g x) := by
  ext i
  obtain ⟨j, rfl⟩ := (finRotate f).surjective i
  rw [indFrobenius_apply_finRotate, toInd_apply, toInd_apply]
  split_ifs with h
  · have hg := g.hom_frobenius (D.frobeniusEquiv.symm^[j] x)
    rw [pull_obj_frobenius] at hg
    have hfj : f - j = 1 := by omega
    rw [← hg, LeftInverse.iterate_iterate_of_ge (fun y => D.frobenius_frobeniusEquiv_symm y)
      j.isLt.le, hfj, iterate_one, Fin.coe_finRotate_eq_ite, ite_eq_left h,
      iterate_zero_apply]
  · rw [Fin.coe_finRotate_of_add_one_lt (by omega), iterate_succ_apply,
      D.frobeniusEquiv_symm_frobenius]

/-- Pull is left adjoint to induction: a morphism `g : pull D ⟶ D'` corresponds to the morphism
`D ⟶ ind D'` whose copy of index `i` is `g ∘ Φ⁻ⁱ`, and a morphism `h : D ⟶ ind D'` to its copy of
index `0`. -/
noncomputable def pullIndAdjunction : pull hσ ⊣ ind hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D D' :=
        { toFun g := ofHom (toInd hσ g) (toInd_frobenius hσ g)
          invFun h := ofHom (IndSpace.proj₀ ∘ₗ h.hom) fun x => by
            have hx := Semiconj.iterate_right h.hom_frobenius f x
            simp [hx, indFrobenius_iterate_degree_apply_zero]
          left_inv g := by ext x; simp [toInd_apply]
          right_inv h := by
            ext x i
            have hx := Semiconj.iterate_right h.hom_frobenius i (D.frobeniusEquiv.symm^[i] x)
            simp only [(RightInverse.iterate (fun y => D.frobenius_frobeniusEquiv_symm y) i) x]
              at hx
            simp [toInd_apply, hx, indFrobenius_iterate_apply_self] }
      homEquiv_naturality_left_symm _ _ := (rfl)
      homEquiv_naturality_right _ _ := (rfl) }

@[simp]
theorem pullIndAdjunction_homEquiv_apply {D : FiniteIsocrystal.{u} σ}
    {D' : FiniteIsocrystal.{u} σ'} (g : (pull hσ).obj D ⟶ D') (x : D) (i : Fin f) :
    ((pullIndAdjunction hσ).homEquiv D D' g).hom x i = g.hom (D.frobeniusEquiv.symm^[i] x) :=
  (rfl)

@[simp]
theorem pullIndAdjunction_homEquiv_symm_apply {D : FiniteIsocrystal.{u} σ}
    {D' : FiniteIsocrystal.{u} σ'} (h : D ⟶ (ind hσ).obj D') (x : D) :
    (((pullIndAdjunction hσ).homEquiv D D').symm h).hom x = h.hom x 0 :=
  (rfl)

omit [NeZero f] in
/-- The map `ind D' → D` adjoint to a morphism `g : D' ⟶ pull D`: it sends the copy of index `i`
to `Φ ^ i ∘ g`. -/
private def fromInd {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : D' ⟶ (pull hσ).obj D) : IndSpace σ f D' →ₗ[L] D where
  toFun y := ∑ i : Fin f, D.frobenius^[i] (g.hom (y i))
  map_add' y z := by simp [iterate_map_add, Finset.sum_add_distrib]
  map_smul' a y := by
    simp only [IndSpace.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, frobenius_iterate_smul, AlgEquiv.iterate_apply_iterate_symm_apply]

omit [NeZero f] in
private theorem fromInd_apply {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : D' ⟶ (pull hσ).obj D) (y : IndSpace σ f D') :
    fromInd hσ g y = ∑ i : Fin f, D.frobenius^[i] (g.hom (y i)) := (rfl)

omit [NeZero f] in
private theorem fromInd_frobenius {D : FiniteIsocrystal.{u} σ} {D' : FiniteIsocrystal.{u} σ'}
    (g : D' ⟶ (pull hσ).obj D) (y : IndSpace σ f D') :
    fromInd hσ g (indFrobenius hσ D'.frobenius y) = D.frobenius (fromInd hσ g y) := by
  rw [fromInd_apply, fromInd_apply, map_sum, ← Equiv.sum_comp (finRotate f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [indFrobenius_apply_finRotate, ← iterate_succ_apply' D.frobenius]
  split_ifs with h
  · have hg := g.hom_frobenius (y j)
    rw [pull_obj_frobenius] at hg
    rw [Fin.coe_finRotate_eq_ite, ite_eq_left h, iterate_zero_apply, hg, Nat.succ_eq_add_one, h]
  · rw [Fin.coe_finRotate_of_add_one_lt (by omega)]

/-- Induction is left adjoint to pull: a morphism `h : ind D' ⟶ D` corresponds to its restriction
to the copy of index `0`, and a morphism `g : D' ⟶ pull D` to the morphism `ind D' ⟶ D` sending
the copy of index `i` to `Φ ^ i ∘ g`. -/
def indPullAdjunction : ind hσ ⊣ pull hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D' D :=
        { toFun h := ofHom (h.hom ∘ₗ IndSpace.single₀) fun v => by
            have hv := Semiconj.iterate_right h.hom_frobenius f (IndSpace.single 0 v)
            simp only [indFrobenius_iterate_degree_single_zero] at hv
            simpa using hv
          invFun g := ofHom (fromInd hσ g) (fromInd_frobenius hσ g)
          left_inv h := by
            ext y
            conv_rhs => rw [← IndSpace.sum_single y]
            simp only [fromInd_apply, LinearMap.coe_comp, comp_apply,
              IndSpace.single₀_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi := Semiconj.iterate_right h.hom_frobenius i (IndSpace.single 0 (y i))
            simp only [indFrobenius_iterate_single_zero] at hi
            exact hi.symm
          right_inv g := by
            ext v
            simp only [LinearMap.coe_comp, comp_apply, IndSpace.single₀_apply,
              fromInd_apply, IndSpace.single_apply]
            rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi, iterate_map_zero])
              (by simp)]
            simp }
      homEquiv_naturality_left_symm _ _ := (rfl)
      homEquiv_naturality_right _ _ := (rfl) }

@[simp]
theorem indPullAdjunction_homEquiv_apply {D' : FiniteIsocrystal.{u} σ'}
    {D : FiniteIsocrystal.{u} σ} (h : (ind hσ).obj D' ⟶ D) (v : D') :
    ((indPullAdjunction hσ).homEquiv D' D h).hom v = h.hom (IndSpace.single 0 v) :=
  (rfl)

@[simp]
theorem indPullAdjunction_homEquiv_symm_apply {D' : FiniteIsocrystal.{u} σ'}
    {D : FiniteIsocrystal.{u} σ} (g : D' ⟶ (pull hσ).obj D) (y : IndSpace σ f D') :
    (((indPullAdjunction hσ).homEquiv D' D).symm g).hom y =
      ∑ i : Fin f, D.frobenius^[i] (g.hom (y i)) :=
  (rfl)

/-- The copy of index `i` of the unit `D ⟶ ind (pull D)` is `Φ⁻ⁱ`. -/
@[simp]
theorem pullIndAdjunction_unit_app_hom_apply (D : FiniteIsocrystal.{u} σ) (x : D) (i : Fin f) :
    DFunLike.coe (F := D →ₗ[L] IndSpace σ f D) ((pullIndAdjunction hσ).unit.app D).hom x i =
      D.frobeniusEquiv.symm^[i] x := by
  rw [← Adjunction.homEquiv_id]
  refine (pullIndAdjunction_homEquiv_apply hσ _ x i).trans ?_
  rw [hom_id, LinearMap.id_apply]

/-- The counit `ind (pull D) ⟶ D` sends `y` to the sum over `i` of `Φ ^ i` applied to the copy of
index `i` of `y`. -/
theorem indPullAdjunction_counit_app_hom_apply (D : FiniteIsocrystal.{u} σ)
    (y : IndSpace σ f ((pull hσ).obj D)) :
    ((indPullAdjunction hσ).counit.app D).hom y = ∑ i : Fin f, D.frobenius^[i] (y i) :=
  (rfl)

/-- The counit `ind (pull D) ⟶ D` is `Φ ^ i` on the copy of index `i`. -/
@[simp]
theorem indPullAdjunction_counit_app_hom_single (D : FiniteIsocrystal.{u} σ) (i : Fin f) (x : D) :
    DFunLike.coe (F := IndSpace σ f D →ₗ[L] D) ((indPullAdjunction hσ).counit.app D).hom
      (IndSpace.single i x) = D.frobenius^[i] x := by
  refine (indPullAdjunction_counit_app_hom_apply hσ D _).trans ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, iterate_map_zero]) (by simp)]
  simp

/-- The unit `D ⟶ ind (pull D)` followed by the counit `ind (pull D) ⟶ D` is multiplication
by `f`. -/
theorem pullIndAdjunction_unit_app_comp_indPullAdjunction_counit_app (D : FiniteIsocrystal.{u} σ) :
    (pullIndAdjunction hσ).unit.app D ≫ (indPullAdjunction hσ).counit.app D = f • 𝟙 D := by
  refine hom_ext <| LinearMap.ext fun x => ?_
  rw [hom_comp, LinearMap.comp_apply, hom_nsmul, hom_id, LinearMap.smul_apply, LinearMap.id_apply]
  refine (indPullAdjunction_counit_app_hom_apply hσ D _).trans ?_
  simp

end Adjunction

end TauCeti.FiniteIsocrystal
