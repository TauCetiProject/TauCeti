/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fin.Shuffle
public import TauCeti.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Basic

/-!
# The shuffle product of tensors

For a module `M` over a commutative semiring `R`, the shuffle product of `x : ⨂[R]^m M` and
`y : ⨂[R]^n M` is the sum, over the `(m, n)`-shuffles `e` (`TauCeti.finShuffles m n`), of the
tensor `x ⊗ y` with its `m + n` factors placed along `e`. On pure tensors,
`(a₀ ⊗ ⋯ ⊗ a_{m-1}) * (b₀ ⊗ ⋯ ⊗ b_{n-1})` is the sum of the `(m + n).choose m` interleavings of the
two words that keep the order of the letters within each word. This is
`TensorPower.shuffle : ⨂[R]^m M →ₗ[R] ⨂[R]^n M →ₗ[R] ⨂[R]^(m + n) M`.

The shuffle product is commutative, associative and unital, up to the casts identifying the tensor
powers of equal degrees (`TensorPower.cast`). The symmetric tensors are closed under it, and on
them it is the multiplication of the algebra of symmetric tensors: the sum over the cosets of
`S_m × S_n` in `S_{m+n}` of the permuted tensors `x ⊗ y`, with one representative per coset.
This makes `⨁ n, TensorPower.symmetricTensors R M n` a commutative graded `R`-algebra, with the
empty tensor as unit and the scalars in degree zero.

No factorial is inverted. The diagonal tensors `v^[n] = v ⊗ ⋯ ⊗ v` satisfy
`v^[m] * v^[n] = (m + n).choose m • v^[m + n]` (`TensorPower.shuffle_tprod_const`), the
multiplication rule of divided powers. So `v^[1] * v^[1] = 2 • v^[2]`, which vanishes over `𝔽₂`
although `v^[2]` does not; the concatenation product of the tensor algebra would give `v^[2]`.

## Main declarations

* `TensorPower.shuffle`: the shuffle product, with `TensorPower.shuffle_tprod_tprod` on pure
  tensors.
* `TensorPower.shuffle_comm`, `TensorPower.shuffle_assoc`, `TensorPower.one_shuffle` and
  `TensorPower.shuffle_one`: the shuffle product is commutative, associative and unital.
* `TensorPower.shuffle_tprod_const`: the multiplication rule `v^[m] * v^[n] = (m + n).choose m •
  v^[m + n]` of diagonal tensors.
* `TensorPower.shuffle_mem_symmetricTensors`: symmetric tensors are closed under the shuffle
  product, and `TensorPower.shuffleSymmetricTensors` is the restricted bilinear map.
* `TensorPower.map_shuffle`, `TensorPower.mapSymmetricTensors_shuffleSymmetricTensors`: the shuffle
  product commutes with the maps induced by a linear map `M →ₗ[R] N`.
* `TensorPower.symmetricTensors.gCommSemiring`, `TensorPower.symmetricTensors.gAlgebra`: the
  symmetric tensors of all degrees form a commutative graded `R`-algebra, so that
  `⨁ n, TensorPower.symmetricTensors R M n` is a commutative `R`-algebra.
* `TensorPower.symmetricTensors.gMul_def`, `TensorPower.symmetricTensors.algebraMap_apply`: the
  product of that algebra is the shuffle product, and its scalars sit in degree zero.
* `TensorPower.of_tprod_const_pow`: in that algebra, the `k`-th power of a vector `v` in degree
  one is `k! • v^[k]`.

## Implementation notes

The algebraic laws are proved on pure tensors by multilinear extensionality, where they reduce to
the combinatorial identities for shuffles in `TauCeti.Data.Fin.Shuffle`. This, and the structure
of the graded instances, follows Mathlib's concatenation algebra of tensor powers
(`TensorPower.mul_assoc`, `TensorPower.gsemiring`, `TensorPower.galgebra`).

## References

* [N. Roby, *Lois polynômes et lois formelles en théorie des modules* (1963), III §§5–6][Roby-1963]
-/

public section

noncomputable section

open PiTensorProduct Finset TauCeti
open scoped TensorProduct DirectSum

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

namespace TensorPower

variable {m n p : ℕ}

/-- The shuffle product `⨂[R]^m M × ⨂[R]^n M → ⨂[R]^(m + n) M`: the sum over the `(m, n)`-shuffles
`e` of the tensor `x ⊗ y`, indexed by `Fin m ⊕ Fin n`, with its factors placed along `e`. -/
def shuffle : ⨂[R]^m M →ₗ[R] ⨂[R]^n M →ₗ[R] ⨂[R]^(m + n) M :=
  ∑ e ∈ finShuffles m n, (TensorProduct.mk R _ _).compr₂
    ((reindex R (fun _ ↦ M) e).toLinearMap ∘ₗ (tmulEquiv R M).toLinearMap)

/-- The shuffle product is the sum over the shuffles `e` of `x ⊗ y` reindexed along `e`. -/
theorem shuffle_apply (x : ⨂[R]^m M) (y : ⨂[R]^n M) :
    shuffle x y = ∑ e ∈ finShuffles m n, reindex R (fun _ ↦ M) e (tmulEquiv R M (x ⊗ₜ y)) := by
  simp [shuffle, LinearMap.sum_apply]

/-- The shuffle product of two pure tensors is the sum of the interleavings of the two words that
keep the order of the letters within each word. -/
@[simp]
theorem shuffle_tprod_tprod (a : Fin m → M) (b : Fin n → M) :
    shuffle (tprod R a) (tprod R b) =
      ∑ e ∈ finShuffles m n, tprod R (Sum.elim a b ∘ e.symm) := by
  simp only [shuffle_apply, tmulEquiv_apply, reindex_tprod, Function.comp_def]

/-- The shuffle product is commutative, up to the cast identifying `⨂[R]^(n + m) M` with
`⨂[R]^(m + n) M`. -/
theorem shuffle_comm (x : ⨂[R]^m M) (y : ⨂[R]^n M) :
    cast R M (add_comm n m) (shuffle y x) = shuffle x y := by
  suffices h : (shuffle (R := R) (M := M) (m := n) (n := m)).flip.compr₂
      (cast R M (add_comm n m)).toLinearMap = shuffle from
    LinearMap.congr_fun₂ h x y
  ext a b
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂_apply, LinearMap.flip_apply,
    shuffle_tprod_tprod, map_sum, LinearEquiv.coe_toLinearMap, cast_tprod]
  rw [sum_finShuffles_comm]
  refine sum_congr rfl fun e _ ↦ congrArg (tprod R) (funext fun i ↦ ?_)
  simp only [Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Fin.cast_cast, Fin.cast_eq_self, Equiv.sumComm_symm, Equiv.sumComm_apply]
  rcases e.symm i with j | j <;> simp

/-- The empty tensor is a left unit for the shuffle product. -/
theorem one_shuffle (x : ⨂[R]^n M) :
    cast R M (zero_add n) (shuffle (tprod R Fin.elim0) x) = x := by
  suffices h : (cast R M (zero_add n)).toLinearMap ∘ₗ shuffle (tprod R Fin.elim0) =
      LinearMap.id from LinearMap.congr_fun h x
  ext b
  have hterm : ∀ e ∈ finShuffles 0 n,
      cast R M (zero_add n) (tprod R (Sum.elim Fin.elim0 b ∘ e.symm)) = tprod R b := by
    intro e he
    rw [cast_tprod]
    refine congrArg (tprod R) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, ← apply_inr_eq_cast_of_mem_finShuffles_zero he i,
      Equiv.symm_apply_apply, Sum.elim_inr]
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, shuffle_tprod_tprod,
    LinearEquiv.coe_toLinearMap, map_sum, LinearMap.id_coe, id_eq]
  rw [sum_congr rfl hterm, sum_const, card_finShuffles, Nat.choose_zero_right, one_smul]

/-- The empty tensor is a right unit for the shuffle product. -/
theorem shuffle_one (x : ⨂[R]^m M) :
    cast R M (add_zero m) (shuffle x (tprod R Fin.elim0)) = x := by
  rw [← shuffle_comm x (tprod R Fin.elim0), cast_cast]
  exact one_shuffle x

/-- The shuffle product is associative, up to the cast identifying `⨂[R]^(m + n + p) M` with
`⨂[R]^(m + (n + p)) M`. -/
theorem shuffle_assoc (x : ⨂[R]^m M) (y : ⨂[R]^n M) (z : ⨂[R]^p M) :
    cast R M (add_assoc m n p) (shuffle (shuffle x y) z) = shuffle x (shuffle y z) := by
  suffices h : (LinearMap.llcomp R _ _ _
        ((shuffle (R := R) (M := M) (m := m + n) (n := p)).compr₂
          (cast R M (add_assoc m n p)).toLinearMap)).comp (shuffle (m := m) (n := n)) =
      (LinearMap.llcomp R _ _ _ (LinearMap.lflip (R := R)).toLinearMap <|
        (LinearMap.llcomp R _ _ _ (shuffle (m := m) (n := n + p)).flip).comp
          (shuffle (m := n) (n := p))).flip from
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun h x) y) z
  ext a b c
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.llcomp_apply,
    LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.lflip_apply,
    LinearEquiv.coe_toLinearMap, shuffle_tprod_tprod, map_sum, LinearMap.sum_apply, cast_tprod]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine (sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ ?_).trans
    ((sum_finShuffles_assoc fun ρ ↦ tprod R (Sum.elim a (Sum.elim b c) ∘ ρ.symm)).trans
      (sum_congr rfl fun e _ ↦ sum_congr rfl fun f _ ↦ ?_))
  · refine congrArg (tprod R) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Equiv.refl_symm, Equiv.symm_symm]
    rcases e.symm (Fin.cast _ i) with j | k
    · simp only [Sum.map_inl, Sum.elim_inl, Function.comp_apply]
      rcases f.symm j with j | j <;> simp
    · simp
  · refine congrArg (tprod R) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Equiv.refl_symm]
    rcases e.symm i with j | j <;> simp

/-- Shuffling the scalar `r` in degree zero into a tensor multiplies it by `r`. -/
theorem algebraMap₀_shuffle (r : R) (x : ⨂[R]^n M) :
    cast R M (zero_add n) (shuffle (algebraMap₀ r) x) = r • x := by
  rw [algebraMap₀_eq_smul_one, map_smul, LinearMap.smul_apply, map_smul, gOne_def, one_shuffle]

/-- The diagonal tensors `v^[n] = v ⊗ ⋯ ⊗ v` multiply like divided powers:
`v^[m] * v^[n] = (m + n).choose m • v^[m + n]`. -/
theorem shuffle_tprod_const (v : M) :
    shuffle (tprod R fun _ : Fin m ↦ v) (tprod R fun _ : Fin n ↦ v) =
      (m + n).choose m • tprod R fun _ ↦ v := by
  rw [shuffle_tprod_tprod, ← card_finShuffles, ← sum_const]
  refine sum_congr rfl fun e _ ↦ congrArg (tprod R) (funext fun i ↦ ?_)
  rw [Function.comp_apply]
  cases e.symm i <;> simp

/-- Symmetric tensors are closed under the shuffle product. -/
theorem shuffle_mem_symmetricTensors {x : ⨂[R]^m M} {y : ⨂[R]^n M}
    (hx : x ∈ symmetricTensors R M m) (hy : y ∈ symmetricTensors R M n) :
    shuffle x y ∈ symmetricTensors R M (m + n) := by
  refine mem_symmetricTensors.mpr fun σ ↦ ?_
  rw [shuffle_apply, map_sum]
  refine (sum_congr rfl fun e _ ↦
    reindex_reindex (R := R) (s := fun _ ↦ M) e σ (tmulEquiv R M (x ⊗ₜ y))).trans ?_
  -- a sum over shuffles of a tensor unchanged by permuting the two blocks is symmetric
  have hblock : ∀ (α : Equiv.Perm (Fin m)) (γ : Equiv.Perm (Fin n))
      (ρ : Fin m ⊕ Fin n ≃ Fin (m + n)),
      reindex R (fun _ ↦ M) ((α.sumCongr γ).trans ρ) (tmulEquiv R M (x ⊗ₜ y)) =
        reindex R (fun _ ↦ M) ρ (tmulEquiv R M (x ⊗ₜ y)) := fun α γ ρ ↦ by
    rw [← reindex_reindex, reindex_sumCongr_tmulEquiv, mem_symmetricTensors.mp hx,
      mem_symmetricTensors.mp hy]
  exact sum_finShuffles_trans (fun ρ ↦ reindex R (fun _ ↦ M) ρ (tmulEquiv R M (x ⊗ₜ y)))
    hblock σ

/-- The shuffle product of symmetric tensors. -/
def shuffleSymmetricTensors :
    symmetricTensors R M m →ₗ[R] symmetricTensors R M n →ₗ[R] symmetricTensors R M (m + n) :=
  LinearMap.mk₂ R
    (fun x y ↦ ⟨shuffle (x : ⨂[R]^m M) y, shuffle_mem_symmetricTensors x.property y.property⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add, LinearMap.add_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_smul, map_smul, LinearMap.smul_apply]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun _ _ _ ↦ Subtype.ext (by simp only [Submodule.coe_smul, map_smul]))

/-- The shuffle product of symmetric tensors is their shuffle product as tensors. -/
@[simp]
theorem coe_shuffleSymmetricTensors_apply (x : symmetricTensors R M m)
    (y : symmetricTensors R M n) :
    (shuffleSymmetricTensors x y : ⨂[R]^(m + n) M) = shuffle (x : ⨂[R]^m M) y := by
  rw [shuffleSymmetricTensors, LinearMap.mk₂_apply]

section map

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- Applying a linear map to every tensor factor commutes with the shuffle product. -/
@[simp]
theorem map_shuffle (f : M →ₗ[R] N) (x : ⨂[R]^m M) (y : ⨂[R]^n M) :
    PiTensorProduct.map (fun _ ↦ f) (shuffle x y) =
      shuffle (PiTensorProduct.map (fun _ ↦ f) x) (PiTensorProduct.map (fun _ ↦ f) y) := by
  suffices h : (shuffle (R := R) (M := M) (m := m) (n := n)).compr₂
      (PiTensorProduct.map fun _ ↦ f) =
      shuffle.compl₁₂ (PiTensorProduct.map fun _ ↦ f) (PiTensorProduct.map fun _ ↦ f) from
    LinearMap.congr_fun₂ h x y
  ext a b
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    shuffle_tprod_tprod, map_sum, map_tprod]
  refine sum_congr rfl fun e _ ↦ congrArg (tprod R) (funext fun i ↦ ?_)
  simp only [Function.comp_apply]
  cases e.symm i <;> simp

/-- The map on symmetric tensors induced by a linear map commutes with the shuffle product. -/
@[simp]
theorem mapSymmetricTensors_shuffleSymmetricTensors (f : M →ₗ[R] N)
    (x : symmetricTensors R M m) (y : symmetricTensors R M n) :
    mapSymmetricTensors f (m + n) (shuffleSymmetricTensors x y) =
      shuffleSymmetricTensors (mapSymmetricTensors f m x) (mapSymmetricTensors f n y) :=
  Subtype.ext (by simp only [coe_mapSymmetricTensors_apply, coe_shuffleSymmetricTensors_apply,
    map_shuffle])

end map

/-! ### The algebra of symmetric tensors -/

/-- The symmetric tensors have the empty tensor `1 : ⨂[R]^0 M` in degree zero. -/
instance symmetricTensors.gOne : GradedMonoid.GOne fun n ↦ symmetricTensors R M n where
  one := ⟨tprod R Fin.elim0, by simp⟩

/-- The symmetric tensors are multiplied by the shuffle product. -/
instance symmetricTensors.gMul : GradedMonoid.GMul fun n ↦ symmetricTensors R M n where
  mul x y := shuffleSymmetricTensors x y

/-- The unit of the symmetric tensors is the empty tensor. -/
@[simp]
theorem symmetricTensors.coe_gOne :
    ((@GradedMonoid.GOne.one ℕ (fun n ↦ symmetricTensors R M n) _ _ : symmetricTensors R M 0) :
      ⨂[R]^0 M) = tprod R Fin.elim0 :=
  (rfl)

/-- The product of two symmetric tensors is their shuffle product. -/
@[simp]
theorem symmetricTensors.coe_gMul (x : symmetricTensors R M m) (y : symmetricTensors R M n) :
    ((@GradedMonoid.GMul.mul ℕ (fun n ↦ symmetricTensors R M n) _ _ _ _ x y :
      symmetricTensors R M (m + n)) : ⨂[R]^(m + n) M) =
      shuffle (x : ⨂[R]^m M) y :=
  coe_shuffleSymmetricTensors_apply x y

/-- The graded multiplication of the symmetric tensors is `shuffleSymmetricTensors`. -/
theorem symmetricTensors.gMul_def (x : symmetricTensors R M m) (y : symmetricTensors R M n) :
    @GradedMonoid.GMul.mul ℕ (fun n ↦ symmetricTensors R M n) _ _ _ _ x y =
      shuffleSymmetricTensors x y :=
  (rfl)

/-- Two graded symmetric tensors are equal if their degrees are equal and their tensors agree up to
the cast between the degrees. -/
theorem symmetricTensors.gradedMonoid_eq_of_cast
    {a b : GradedMonoid fun n ↦ symmetricTensors R M n} (h : a.fst = b.fst)
    (h2 : cast R M h a.snd = b.snd) : a = b := by
  obtain ⟨i, a⟩ := a
  obtain ⟨j, b⟩ := b
  obtain rfl : i = j := h
  simp only [cast_refl, LinearEquiv.refl_apply] at h2
  rw [Subtype.ext h2]

/-- Two graded symmetric tensors given by their degrees and tensors are equal if the degrees are
equal and the tensors agree up to the cast between the degrees. -/
theorem symmetricTensors.mk_eq_mk_of_cast {i j : ℕ} {a : symmetricTensors R M i}
    {b : symmetricTensors R M j} (h : i = j) (h2 : cast R M h (a : ⨂[R]^i M) = b) :
    GradedMonoid.mk (A := fun n ↦ symmetricTensors R M n) i a = .mk j b :=
  gradedMonoid_eq_of_cast h h2

/-- The symmetric tensors form a graded monoid under the shuffle product. -/
instance symmetricTensors.gMonoid : GradedMonoid.GMonoid fun n ↦ symmetricTensors R M n :=
  { symmetricTensors.gMul, symmetricTensors.gOne with
    one_mul := fun a ↦ gradedMonoid_eq_of_cast (zero_add _) (by
      simp only [GradedMonoid.snd_mul, GradedMonoid.snd_one, coe_gMul, coe_gOne]
      exact one_shuffle _)
    mul_one := fun a ↦ gradedMonoid_eq_of_cast (add_zero _) (by
      simp only [GradedMonoid.snd_mul, GradedMonoid.snd_one, coe_gMul, coe_gOne]
      exact shuffle_one _)
    mul_assoc := fun a b c ↦ gradedMonoid_eq_of_cast (add_assoc _ _ _) (by
      simp only [GradedMonoid.snd_mul, coe_gMul]
      exact shuffle_assoc _ _ _) }

/-- The symmetric tensors form a commutative graded semiring under the shuffle product, with the
natural numbers in degree zero. -/
instance symmetricTensors.gCommSemiring :
    DirectSum.GCommSemiring fun n ↦ symmetricTensors R M n :=
  { symmetricTensors.gMonoid with
    mul_zero := fun _ ↦ map_zero _
    zero_mul := fun _ ↦ LinearMap.map_zero₂ _ _
    mul_add := fun _ _ _ ↦ map_add _ _ _
    add_mul := fun _ _ _ ↦ LinearMap.map_add₂ _ _ _ _
    natCast := fun k ↦ (symmetricTensorsZeroEquiv R M).symm k
    natCast_zero := by simp only [Nat.cast_zero, map_zero]
    natCast_succ := fun k ↦ by
      simp only [Nat.cast_succ, map_add]
      exact Subtype.ext (by simp [algebraMap₀_one, gOne_def])
    mul_comm := fun a b ↦ gradedMonoid_eq_of_cast (add_comm _ _) (by
      simp only [GradedMonoid.snd_mul, coe_gMul]
      exact shuffle_comm _ _) }

/-- The symmetric tensors form a commutative graded algebra, with the scalars in degree zero. -/
instance symmetricTensors.gAlgebra : DirectSum.GAlgebra R fun n ↦ symmetricTensors R M n where
  toFun := (symmetricTensorsZeroEquiv R M).symm.toLinearMap.toAddMonoidHom
  map_one := Subtype.ext (by simp [algebraMap₀_one, gOne_def])
  map_mul r s := mk_eq_mk_of_cast rfl (by
    simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, coe_gMul,
      coe_symmetricTensorsZeroEquiv_symm_apply]
    rw [← smul_eq_mul, map_smul, ← algebraMap₀_shuffle, cast_cast, cast_refl,
      LinearEquiv.refl_apply])
  commutes r x := gradedMonoid_eq_of_cast (add_comm _ _) (by
    simp only [GradedMonoid.snd_mul, coe_gMul]
    exact shuffle_comm _ _)
  smul_def r x := by
    obtain ⟨i, a⟩ := x
    refine (GradedMonoid.smul_mk (A := fun n ↦ symmetricTensors R M n) r a).trans
      ((mk_eq_mk_of_cast (zero_add i).symm ?_).trans (GradedMonoid.mk_mul_mk _ _ _).symm)
    simp only [Submodule.coe_smul, coe_gMul, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_toLinearMap, coe_symmetricTensorsZeroEquiv_symm_apply]
    rw [← algebraMap₀_shuffle, cast_cast, cast_refl, LinearEquiv.refl_apply]

/-- The structure map of the graded algebra of symmetric tensors sends a scalar to the
corresponding symmetric tensor of degree zero. -/
theorem symmetricTensors.gAlgebra_toFun_def (r : R) :
    DirectSum.GAlgebra.toFun (A := fun n ↦ symmetricTensors R M n) r =
      (symmetricTensorsZeroEquiv R M).symm r :=
  (rfl)

/-- The algebra map into the direct sum of the symmetric tensors sends a scalar to the
corresponding symmetric tensor in degree zero. -/
theorem symmetricTensors.algebraMap_apply (r : R) :
    algebraMap R (⨁ n, symmetricTensors R M n) r =
      DirectSum.of (fun n ↦ symmetricTensors R M n) 0 ((symmetricTensorsZeroEquiv R M).symm r) :=
  (rfl)

/-- In the algebra of symmetric tensors, the `k`-th power of a vector `v` in degree one is
`k! • v^[k]`, where `v^[k] = v ⊗ ⋯ ⊗ v` is the diagonal tensor. -/
theorem of_tprod_const_pow (v : M) (k : ℕ) :
    DirectSum.of (fun n ↦ symmetricTensors R M n) 1
        ⟨tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩ ^ k =
      DirectSum.of (fun n ↦ symmetricTensors R M n) k
        (k.factorial • ⟨tprod R fun _ ↦ v, tprod_const_mem_symmetricTensors v⟩) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, one_smul, DirectSum.one_def]
    refine congrArg _ (Subtype.ext ?_)
    rw [symmetricTensors.coe_gOne]
    exact congrArg (tprod R) (funext fun i ↦ i.elim0)
  | succ k ih =>
    rw [pow_succ, ih, DirectSum.of_mul_of]
    refine congrArg _ (Subtype.ext ?_)
    rw [symmetricTensors.coe_gMul, Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul R,
      LinearMap.map_smul₂, shuffle_tprod_const]
    simp [Nat.cast_smul_eq_nsmul, smul_smul, Nat.factorial_succ, mul_comm]

end TensorPower
