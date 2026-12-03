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
public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import TauCeti.Data.Fin.Basic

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
* `TauCeti.FiniteIsocrystal.indStandardBlockEquiv_indFrobenius`: the induction of `D(s, r)` is
  `D(s, r * f)`.
* `TauCeti.FiniteIsocrystal.standardBlockFrobenius_one_iterate`: the pull of `D(s, 1)` is
  `D(s * f, 1)`.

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

/-- If `g` is a right inverse of `φ`, then `φ ^ (n + 1) ∘ g ^ n = φ`. -/
private theorem iterate_succ_apply_iterate {α : Type*} {φ g : α → α} (h : RightInverse g φ)
    (n : ℕ) (x : α) : φ^[n + 1] (g^[n] x) = φ x := by
  rw [iterate_succ_apply', (h.iterate n) x]

/-- If `g` is a left inverse of `φ`, then `g ^ (n + 1) ∘ φ = g ^ n`. -/
private theorem iterate_succ_apply_of_leftInverse {α : Type*} {φ g : α → α}
    (h : LeftInverse g φ) (n : ℕ) (x : α) : g^[n + 1] (φ x) = g^[n] x := by
  rw [iterate_succ_apply, h x]

/-- A ring endomorphism equal to `σ ^ f` acts as the `f`-th iterate of `σ`. -/
private theorem apply_eq_iterate {τ : L →+* L} (hτ : τ = (σ : L →+* L) ^ f) (a : L) :
    τ a = σ^[f] a := by
  rw [hτ, RingHom.coe_pow]
  rfl

/-- The `n`-th iterate of the Frobenius is `σ ^ n`-semilinear. -/
private theorem frobenius_iterate_smul (D : FiniteIsocrystal.{u} σ) (n : ℕ) (a : L) (x : D) :
    D.frobenius^[n] (a • x) = σ^[n] a • D.frobenius^[n] x := by
  simpa using TauCeti.iterate_map_smulₛₗ D.frobenius n a x

/-- The `n`-th iterate of the inverse Frobenius is `σ⁻ⁿ`-semilinear. -/
private theorem frobeniusEquiv_symm_iterate_smul (D : FiniteIsocrystal.{u} σ) (n : ℕ) (a : L)
    (x : D) :
    D.frobeniusEquiv.symm^[n] (a • x) = σ.symm^[n] a • D.frobeniusEquiv.symm^[n] x := by
  simpa using TauCeti.iterate_map_smulₛₗ D.frobeniusEquiv.symm n a x

/-! ### Pull -/

section Pull

variable (hσ : (σ' : L →+* L) = (σ : L →+* L) ^ f)

/-- The `f`-th power of the Frobenius of `D`, as a `σ'`-semilinear map. -/
def pullFrobenius (D : FiniteIsocrystal.{u} σ) : D →ₛₗ[(σ' : L →+* L)] D where
  toFun := D.frobenius^[f]
  map_add' := iterate_map_add D.frobenius f
  map_smul' a x := by
    rw [frobenius_iterate_smul, apply_eq_iterate hσ]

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

@[simp]
theorem pull_map_hom {D₁ D₂ : FiniteIsocrystal.{u} σ} (φ : D₁ ⟶ D₂) :
    ((pull hσ).map φ).hom = φ.hom := (rfl)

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
def single [DecidableEq (Fin f)] (i : Fin f) (v : V) : IndSpace σ f V := mk (Pi.single i v)

@[simp]
theorem single_apply (i j : Fin f) (v : V) :
    (single i v : IndSpace σ f V) j = Pi.single (M := fun _ => V) i v j := (rfl)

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
  · simp [(LeftInverse.iterate (fun x => σ.symm_apply_apply x) _) a]
  · simp [h]

/-- The inclusion of `V` as the copy of index `i`, a `σ ^ i`-semilinear map. -/
private def singleₛₗ (i : Fin f) :
    V →ₛₗ[((σ ^ (i : ℕ) : L ≃ₐ[E] L) : L →+* L)] IndSpace σ f V where
  toFun v := single i v
  map_add' v w := ext fun j => by simp [Pi.single_apply]; split_ifs <;> simp
  map_smul' a v := by simp [single_smul]

instance [Module.Finite L V] : Module.Finite L (IndSpace σ f V) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := L) (M := V)
  refine ⟨⟨Finset.univ.biUnion fun i => s.image (singleₛₗ (σ := σ) i), eq_top_iff.2 ?_⟩⟩
  rintro y -
  rw [← sum_single y]
  refine Submodule.sum_mem _ fun i _ => Submodule.span_mono (fun z hz => ?_)
    (Submodule.image_span_subset_span (singleₛₗ (σ := σ) i) s ⟨y i, by simp [hs], rfl⟩)
  obtain ⟨v, hv, rfl⟩ := hz
  simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
    Finset.coe_image, Set.mem_iUnion, Set.mem_image]
  exact ⟨i, v, hv, rfl⟩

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
  map_add' v w := ext fun j => by simp [Pi.single_apply]; split_ifs <;> simp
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
    simp [iterate_map_mul, (RightInverse.iterate (fun x => σ.apply_symm_apply x) _) a]
  left_inv y := ext fun i => by
    simp only [mk_apply, (LeftInverse.iterate (fun x => σ.symm_apply_apply x) _) _]
    exact b.equivFun.symm_apply_apply (y i)
  right_inv z := funext fun p => by
    simp [(RightInverse.iterate (fun x => σ.apply_symm_apply x) _) _]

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
  · simp [hj, Ne.symm hj, iterate_map_zero]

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
    have hj := Fin.coe_finRotate_eq_ite j
    simp only [IndSpace.mk_apply, Equiv.symm_apply_apply, IndSpace.smul_apply, RingHom.coe_coe]
    split_ifs with h
    · simp only [h, ↓reduceIte] at hj
      have key : ∀ m n, m = n + 1 → σ^[m] (σ.symm^[n] a) = σ a := by
        rintro m n rfl
        exact iterate_succ_apply_iterate (fun x => σ.apply_symm_apply x) n a
      rw [hj, map_smulₛₗ, apply_eq_iterate hτ, key f j h.symm]
      rfl
    · simp only [h, ↓reduceIte] at hj
      rw [hj, iterate_succ_apply_of_leftInverse (fun x => σ.symm_apply_apply x)]


/-- The induced Frobenius sends the copy of index `j` to the copy of index `j + 1`, applying `Φ'`
at the wraparound `j + 1 = f`. -/
theorem indFrobenius_apply_finRotate (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V)
    (j : Fin f) :
    indFrobenius hτ Φ' y (finRotate f j) = if (j : ℕ) + 1 = f then Φ' (y j) else y j := by
  simp only [indFrobenius, LinearMap.coe_mk, AddHom.coe_mk, IndSpace.mk_apply,
    Equiv.symm_apply_apply]

/-- The induced Frobenius on an element supported in the copy of index `j`. -/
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
    have hrot : finRotate f ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hk.ne])
    rw [iterate_succ_apply', ih (by omega), indFrobenius_single, hrot]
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
    have hrot : finRotate f ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hk.ne])
    have h := indFrobenius_apply_finRotate hτ Φ' ((indFrobenius hτ Φ')^[k] y) ⟨k, by omega⟩
    simp only [hrot, hk.ne, ↓reduceIte] at h
    rw [iterate_succ_apply', h, ih]

/-- The `f`-th iterate of the induced Frobenius acts on the copy of index `0` by `Φ'`. -/
theorem indFrobenius_iterate_rank_apply_zero [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (y : IndSpace σ f V) :
    (indFrobenius hτ Φ')^[f] y 0 = Φ' (y 0) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
  have hrot : finRotate (n + 1) ⟨n, by omega⟩ = 0 :=
    Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp)
  have h := indFrobenius_apply_finRotate hτ Φ' ((indFrobenius hτ Φ')^[n] y) ⟨n, by omega⟩
  simp only [hrot, ↓reduceIte] at h
  rw [iterate_succ_apply', h]
  exact congrArg Φ' (indFrobenius_iterate_apply_self hτ Φ' y ⟨n, by omega⟩)

/-- The `f`-th iterate of the induced Frobenius maps the copy of index `0` to itself by `Φ'`. -/
theorem indFrobenius_iterate_rank_single_zero [NeZero f]
    (Φ' : V →ₛₗ[τ] V) (v : V) :
    (indFrobenius hτ Φ')^[f] (IndSpace.single 0 v) = IndSpace.single 0 (Φ' v) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne f)
  have hrot : finRotate (n + 1) ⟨n, by omega⟩ = 0 :=
    Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp)
  rw [iterate_succ_apply', indFrobenius_iterate_single_zero _ _ _ ⟨n, by omega⟩,
    indFrobenius_single, hrot]
  simp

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

end IndFunctor

/-! ### Induction of standard blocks -/

section StandardBlock

variable {ρ : L ≃+* L} (hρ : (ρ : L →+* L) = (σ : L →+* L) ^ f) (π : L) (s : ℤ) (r : ℕ)

/-- The cyclic successor of the position `i + f * k` in `Fin (r * f)`: the position
`(i + 1) + f * k` inside a block of length `f`, and `0 + f * (k + 1)` after its end. -/
private theorem finRotate_finProdFinEquiv (k : Fin r) (j : Fin f) :
    finRotate (r * f) (finProdFinEquiv (k, j)) =
      finProdFinEquiv (if (j : ℕ) + 1 = f then finRotate r k else k, finRotate f j) := by
  apply Fin.ext
  have hk := k.isLt
  have hj := j.isLt
  have hle : f * k + f ≤ f * r := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left f hk
  simp only [Fin.coe_finRotate_eq_ite, finProdFinEquiv_apply_val, Nat.mul_comm r f]
  by_cases hj1 : (j : ℕ) + 1 = f
  · by_cases hk1 : (k : ℕ) + 1 = r
    · have hr : f * r = f * k + f := by rw [← Nat.mul_succ]; congr 1; omega
      simp only [hj1, hk1, ↓reduceIte, Fin.coe_finRotate_eq_ite]
      split_ifs <;> omega
    · have hlt : f * k + f < f * r := by
        rw [← Nat.mul_succ]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      simp only [hj1, hk1, ↓reduceIte, Fin.coe_finRotate_eq_ite, Nat.mul_succ]
      split_ifs <;> omega
  · simp only [hj1, ↓reduceIte]
    split_ifs <;> omega

/-- The coordinates of the induction of `D(s, r)`: the coordinate `k` of the copy of index `i` is
sent to position `i + f * k` and twisted by `σ ^ i`. -/
noncomputable def indStandardBlockEquiv : IndSpace σ f (Fin r → L) ≃ₗ[L] (Fin (r * f) → L) :=
  (IndSpace.basis (Pi.basisFun L (Fin r))).equivFun.trans
    (LinearEquiv.funCongrLeft L L (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)))

@[simp]
theorem indStandardBlockEquiv_apply (y : IndSpace σ f (Fin r → L)) (k : Fin r) (i : Fin f) :
    indStandardBlockEquiv (σ := σ) r y (finProdFinEquiv (k, i)) = σ^[i] (y i k) := by
  simp [indStandardBlockEquiv, LinearEquiv.funCongrLeft_apply]

/-- **The induction of a standard block.** `indStandardBlockEquiv` intertwines the Frobenius of
the induction of `D(s, r)` along `ρ = σ ^ f` with the Frobenius of `D(s, r * f)`. -/
theorem indStandardBlockEquiv_indFrobenius (y : IndSpace σ f (Fin r → L)) :
    indStandardBlockEquiv r (indFrobenius hρ (standardBlockFrobenius ρ π s r) y) =
      standardBlockFrobenius σ.toRingEquiv π s (r * f) (indStandardBlockEquiv r y) := by
  ext m
  obtain ⟨m, rfl⟩ := (finRotate _).surjective m
  obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective m
  rw [standardBlockFrobenius_apply_finRotate, finRotate_finProdFinEquiv,
    indStandardBlockEquiv_apply, indStandardBlockEquiv_apply, indFrobenius_apply_finRotate,
    finProdFinEquiv_apply_val, Fin.coe_finRotate_eq_ite, AlgEquiv.coe_toRingEquiv]
  have hk := k.isLt
  have hle : f * k + f ≤ r * f := by
    rw [← Nat.mul_succ, Nat.mul_comm r f]; exact Nat.mul_le_mul_left f hk
  by_cases hj1 : (j : ℕ) + 1 = f
  · have hcond : (j : ℕ) + f * k + 1 = r * f ↔ (k : ℕ) + 1 = r := by
      rw [Nat.mul_comm r f, show (j : ℕ) + f * k + 1 = f * (k + 1) by rw [Nat.mul_succ]; omega]
      exact Nat.mul_left_cancel_iff (by omega)
    have key : ∀ m, m = (j : ℕ) + 1 → σ^[m] (y j k) = σ (σ^[j] (y j k)) := by
      rintro m rfl
      exact iterate_succ_apply' _ _ _
    simp only [hj1, ↓reduceIte, iterate_zero_apply, standardBlockFrobenius_apply_finRotate, hcond]
    have hρa : ρ (y j k) = σ^[f] (y j k) := apply_eq_iterate hρ _
    rw [hρa, key f hj1.symm]
  · simp only [hj1, ↓reduceIte, iterate_succ_apply', show (j : ℕ) + f * k + 1 ≠ r * f by omega,
      one_mul]

include hρ in
/-- **The pull of a rank-one block.** If `σ` fixes `π`, then the `f`-th power of the Frobenius of
`D(s, 1)` over `σ` is the Frobenius of `D(s * f, 1)` over `ρ = σ ^ f`. -/
theorem standardBlockFrobenius_one_iterate (hσπ : σ π = π) (x : Fin 1 → L) :
    (standardBlockFrobenius σ.toRingEquiv π s 1)^[f] x =
      standardBlockFrobenius ρ π (s * f) 1 x := by
  ext i
  have h := standardBlockFrobenius_iterate_rank_mul_apply (σ := σ.toRingEquiv) (π := π) (s := s)
    hσπ f x i
  rw [one_mul] at h
  have hρa : ρ (x 0) = σ^[f] (x 0) := apply_eq_iterate hρ _
  rw [h, Subsingleton.elim i 0, standardBlockFrobenius_apply,
    Subsingleton.elim ((finRotate 1).symm 0) 0, hρa]
  simp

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
  have hj := Fin.coe_finRotate_eq_ite j
  rw [indFrobenius_apply_finRotate, toInd_apply, toInd_apply]
  split_ifs with h
  · simp only [h, ↓reduceIte] at hj
    have hg := g.hom_frobenius (D.frobeniusEquiv.symm^[j] x)
    rw [pull_obj_frobenius] at hg
    have key : ∀ m, m = (j : ℕ) + 1 →
        D.frobenius^[m] (D.frobeniusEquiv.symm^[j] x) = D.frobenius x := by
      rintro m rfl
      exact iterate_succ_apply_iterate (fun y => D.frobenius_frobeniusEquiv_symm y) _ x
    rw [← hg, key f h.symm, hj, iterate_zero_apply]
  · simp only [h, ↓reduceIte] at hj
    rw [hj, iterate_succ_apply_of_leftInverse (fun y => D.frobeniusEquiv_symm_frobenius y)]

/-- Pull is left adjoint to induction: a morphism `g : pull D ⟶ D'` corresponds to the morphism
`D ⟶ ind D'` whose copy of index `i` is `g ∘ Φ⁻ⁱ`, and a morphism `h : D ⟶ ind D'` to its copy of
index `0`. -/
noncomputable def pullIndAdjunction : pull hσ ⊣ ind hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D D' :=
        { toFun g := ofHom (toInd hσ g) (toInd_frobenius hσ g)
          invFun h := ofHom (IndSpace.proj₀ ∘ₗ h.hom) fun x => by
            have hx := Semiconj.iterate_right h.hom_frobenius f x
            simp [hx, indFrobenius_iterate_rank_apply_zero]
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
    rw [map_smul, frobenius_iterate_smul,
      (RightInverse.iterate (fun b => σ.apply_symm_apply b) i) a]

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
  have hj := Fin.coe_finRotate_eq_ite j
  rw [indFrobenius_apply_finRotate, ← iterate_succ_apply' D.frobenius]
  split_ifs with h
  · simp only [h, ↓reduceIte] at hj
    have hg := g.hom_frobenius (y j)
    rw [pull_obj_frobenius] at hg
    have key : ∀ m, m = (j : ℕ) + 1 →
        D.frobenius^[m] (g.hom (y j)) = D.frobenius^[(j : ℕ) + 1] (g.hom (y j)) := by
      rintro m rfl
      rfl
    rw [hj, iterate_zero_apply, hg, key f h.symm]
  · simp only [h, ↓reduceIte] at hj
    rw [hj]

/-- Induction is left adjoint to pull: a morphism `h : ind D' ⟶ D` corresponds to its restriction
to the copy of index `0`, and a morphism `g : D' ⟶ pull D` to the morphism `ind D' ⟶ D` sending
the copy of index `i` to `Φ ^ i ∘ g`. -/
def indPullAdjunction : ind hσ ⊣ pull hσ :=
  Adjunction.mkOfHomEquiv
    { homEquiv D' D :=
        { toFun h := ofHom (h.hom ∘ₗ IndSpace.single₀) fun v => by
            have hv := Semiconj.iterate_right h.hom_frobenius f (IndSpace.single 0 v)
            simp only [indFrobenius_iterate_rank_single_zero] at hv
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

end Adjunction

end TauCeti.FiniteIsocrystal
