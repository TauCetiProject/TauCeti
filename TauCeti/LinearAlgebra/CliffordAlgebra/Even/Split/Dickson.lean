/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Even.Split.Center
public import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.HyperbolicPair
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

/-!
# The Dickson invariant of the split even form

Let `R` be a commutative ring, `n ≥ 1`, and `q = TauCeti.splitEvenForm R n` the standard split form
of rank `2n`. The centre of the even Clifford algebra `C₀(q)` is `R (1 - z) ⊕ R z` for the central
idempotent `z = TauCeti.splitEvenCentralIdempotent R n` (`TauCeti.splitEvenProdEquivCenterEven`).
An orthogonal automorphism `g` of `q` acts on `C₀(q)` by `CliffordAlgebra.evenEquivOfIsometry`,
hence on its centre, and

`g(z) = d (1 - z) + (1 - d) z`

for a unique idempotent `d : R`: over the locus `d = 1` the automorphism `g` exchanges the two
central idempotents, and over `d = 0` it fixes them. This idempotent is the **Dickson invariant**
`TauCeti.splitEvenDickson g`, the split case of Conrad's `D_q(g)`: on a connected base it is the
element `0` or `1` of `ℤ/2ℤ` by which `g` acts on the étale algebra `Z(C₀(q))`. Nothing is assumed
of `2`.

Composing automorphisms composes their actions on the centre, so the Dickson invariant is additive
in `ℤ/2ℤ`: `d(g h) = d(g) + d(h) - 2 d(g) d(h)`, the exclusive or of the two idempotents. It is
compatible with base change. Write `eᵢ = (δᵢ*, 0)` and `fᵢ = (0, δᵢ)` for the hyperbolic basis of
`M* × M`, `M = Rⁿ`. The orthogonal automorphism `sⱼ` exchanging `eⱼ` and `fⱼ` and fixing the other
basis vectors has Dickson invariant `1`, and for an idempotent `ε` of `R` the orthogonal
automorphism `(1 - ε) + ε sⱼ`, equal to `sⱼ` over `ε = 1` and to the identity over `ε = 0`, has
Dickson invariant `ε`. So every idempotent is a Dickson invariant.

## Main definitions

* `TauCeti.splitEvenDickson`: the Dickson invariant of an orthogonal automorphism of `q`.
* `TauCeti.splitEvenSwap`: the orthogonal automorphism `sⱼ` exchanging `eⱼ` and `fⱼ`.
* `TauCeti.splitEvenMixedSwap`: for an idempotent `ε`, the orthogonal automorphism
  `(1 - ε) + ε sⱼ`.

## Main results

* `TauCeti.evenEquivOfIsometry_splitEvenCentralIdempotent`: `g(z) = d (1 - z) + (1 - d) z` in
  `C₀(q)`, and `TauCeti.splitEvenDickson_eq_of_evenEquivOfIsometry`: this determines `d`.
* `TauCeti.isIdempotentElem_splitEvenDickson`: the Dickson invariant is an idempotent.
* `TauCeti.splitEvenDickson_mul` and `TauCeti.splitEvenDickson_one`: it is a homomorphism to
  `ℤ/2ℤ`, written additively on idempotents.
* `TauCeti.splitEvenDickson_of_splitEvenSpaceBaseChange`: compatibility with base change.
* `TauCeti.splitEvenDickson_splitEvenSwap`: `sⱼ` has Dickson invariant `1`.
* `TauCeti.splitEvenDickson_splitEvenMixedSwap`: `(1 - ε) + ε sⱼ` has Dickson invariant `ε`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: Proposition C.2.2 (p. 309), the definition
  (C.2.2) of `D_q` on p. 313, Proposition C.2.8 (p. 316), and Remark C.3.3 (p. 320), the swap has
  Dickson invariant `1`.
-/

public section

open CliffordAlgebra

namespace TauCeti

variable {R : Type*} [CommRing R] {n : ℕ}

local notation "q" => splitEvenForm R n

local notation "V" => SplitEvenSpace R n

local notation "z" => (splitEvenCentralIdempotent R n : CliffordAlgebra (splitEvenForm R n))

/-! ### Elements of the centre and vectors -/

/-- A vector exchanges `1 - z` and `z`: `v (1 - z) = z v`. -/
private theorem ι_mul_one_sub_splitEvenCentralIdempotent (v : SplitEvenSpace R n) :
    ι q v * (1 - z) = z * ι q v := by
  rw [mul_sub, mul_one, ι_mul_splitEvenCentralIdempotent, sub_mul, one_mul, sub_sub_cancel]

/-- The anticommutator of `a (1 - z) + b z` with a vector `v` is `(a + b) v`. -/
private theorem smul_one_sub_add_smul_mul_ι_add (a b : R) (v : SplitEvenSpace R n) :
    (a • (1 - z) + b • z) * ι q v + ι q v * (a • (1 - z) + b • z) = (a + b) • ι q v := by
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    ι_mul_one_sub_splitEvenCentralIdempotent, ι_mul_splitEvenCentralIdempotent, sub_mul, one_mul]
  module

/-- The image of `z` under the automorphism of an isometry `g` also satisfies
`g(z) v + v g(z) = v` for every vector `v`. -/
private theorem equivOfIsometry_mul_ι_add (g : QuadraticMap.IsometryEquiv q q) (v : V) :
    equivOfIsometry g z * ι q v + ι q v * equivOfIsometry g z = ι q v := by
  have h := congrArg (equivOfIsometry g) (smul_one_sub_add_smul_mul_ι_add (0 : R) 1 (g.symm v))
  rwa [zero_smul, zero_add, one_smul, zero_add, one_smul, map_add, map_mul, map_mul,
    equivOfIsometry_ι, g.apply_symm_apply] at h

/-- A scalar killing the isotropic vector `fᵢ = (0, δᵢ)` in the Clifford algebra is zero. -/
private theorem eq_zero_of_smul_ι_single_eq_zero {r : R} {i : Fin n}
    (h : r • ι q (0, Pi.single i 1) = 0) : r = 0 := by
  refine algebraMap_injective_of_free q (Eq.trans ?_ (map_zero _).symm)
  have hpol : QuadraticMap.polar q (0, Pi.single i 1) (LinearMap.proj i, 0) = 1 := by
    simp [polar_splitEvenForm]
  rw [Algebra.algebraMap_eq_smul_one, ← ι_mul_ι_add_swap_of_polar_eq_one hpol, smul_add,
    ← smul_mul_assoc, ← mul_smul_comm, h, zero_mul, mul_zero, add_zero]

/-- The orthogonal automorphism of a product is the composite of the automorphisms. -/
private theorem orthogonalGroupEquivIsometryEquiv_mul
    (g h : QuadraticMap.orthogonalGroup (splitEvenForm R n)) :
    QuadraticMap.orthogonalGroupEquivIsometryEquiv _ (g * h) =
      (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ h).trans
        (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) :=
  DFunLike.ext _ _ fun v ↦ by
    simp only [QuadraticMap.IsometryEquiv.trans_apply,
      QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
      QuadraticMap.orthogonalGroup.coe_mul_apply]

/-! ### Swapping a hyperbolic pair -/

/-- The vector `fⱼ - eⱼ` of the `j`-th hyperbolic pair. -/
private def swapVector (j : Fin n) : V := (-LinearMap.proj j, Pi.single j 1)

private theorem splitEvenForm_swapVector (j : Fin n) : q (swapVector j) = -1 := by
  simp [swapVector]

/-- `q(fⱼ - eⱼ) = -1` is invertible. -/
private noncomputable local instance (j : Fin n) : Invertible (q (swapVector j)) :=
  ⟨-1, by rw [splitEvenForm_swapVector]; ring, by rw [splitEvenForm_swapVector]; ring⟩

private theorem invOf_splitEvenForm_swapVector (j : Fin n) : ⅟(q (swapVector j)) = -1 := rfl

variable (R) in
/-- **The swap of the `j`-th hyperbolic pair**: the orthogonal automorphism of the split even form
exchanging `eⱼ = (δⱼ*, 0)` and `fⱼ = (0, δⱼ)` and fixing `eᵢ` and `fᵢ` for `i ≠ j`
(`TauCeti.splitEvenSwap_apply`). It is the reflection in `fⱼ - eⱼ`, a vector with
`q(fⱼ - eⱼ) = -1`. -/
noncomputable def splitEvenSwap (j : Fin n) : QuadraticMap.orthogonalGroup (splitEvenForm R n) :=
  QuadraticMap.reflectionOrthogonal q (swapVector j)

/-- The swap of the `j`-th hyperbolic pair is `v ↦ v + (v₁(δⱼ) - v₂(j)) (fⱼ - eⱼ)`. -/
theorem splitEvenSwap_apply (j : Fin n) (v : V) :
    (splitEvenSwap R j : V ≃ₗ[R] V) v =
      v + (v.1 (Pi.single j 1) - v.2 j) • ((-LinearMap.proj j, Pi.single j 1) : V) := by
  rw [splitEvenSwap, QuadraticMap.coe_reflectionOrthogonal, QuadraticMap.reflection_apply,
    invOf_splitEvenForm_swapVector, polar_splitEvenForm, sub_eq_add_neg, ← neg_smul]
  congr 2
  simp only [swapVector, LinearMap.neg_apply, LinearMap.proj_apply]
  ring

/-- The swap `sⱼ` sends `eⱼ = (δⱼ*, 0)` to `fⱼ = (0, δⱼ)`. -/
@[simp]
theorem splitEvenSwap_apply_proj (j : Fin n) :
    (splitEvenSwap R j : V ≃ₗ[R] V) (LinearMap.proj j, 0) = (0, Pi.single j 1) := by
  rw [splitEvenSwap_apply]
  simp

/-- The swap `sⱼ` sends `fⱼ = (0, δⱼ)` to `eⱼ = (δⱼ*, 0)`. -/
@[simp]
theorem splitEvenSwap_apply_single (j : Fin n) :
    (splitEvenSwap R j : V ≃ₗ[R] V) (0, Pi.single j 1) = (LinearMap.proj j, 0) := by
  rw [splitEvenSwap_apply]
  simp

/-- The swap of a hyperbolic pair is an involution. -/
@[simp]
theorem splitEvenSwap_mul_self (j : Fin n) :
    splitEvenSwap R j * splitEvenSwap R j = (1 : QuadraticMap.orthogonalGroup q) :=
  QuadraticMap.reflectionOrthogonal_mul_self _ _

/-- The linear map `v ↦ (1 - ε) v + ε sⱼ(v)`. -/
private noncomputable def mixedSwapLinearMap (j : Fin n) (ε : R) : V →ₗ[R] V :=
  (1 - ε) • LinearMap.id + ε • ((splitEvenSwap R j : V ≃ₗ[R] V) : V →ₗ[R] V)

private theorem mixedSwapLinearMap_apply (j : Fin n) (ε : R) (v : V) :
    mixedSwapLinearMap j ε v = (1 - ε) • v + ε • (splitEvenSwap R j : V ≃ₗ[R] V) v :=
  rfl

/-- **The mixture of the identity and a swap along an idempotent.** For an idempotent `ε` of `R`,
the orthogonal automorphism `v ↦ (1 - ε) v + ε sⱼ(v)` (`TauCeti.splitEvenMixedSwap_apply`), where
`sⱼ` is the swap of the `j`-th hyperbolic pair (`TauCeti.splitEvenSwap`): it is `sⱼ` over `ε = 1`
and the identity over `ε = 0`. -/
noncomputable def splitEvenMixedSwap (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) :
    QuadraticMap.orthogonalGroup (splitEvenForm R n) :=
  have hss (v : V) : (splitEvenSwap R j : V ≃ₗ[R] V) ((splitEvenSwap R j : V ≃ₗ[R] V) v) = v := by
    rw [← QuadraticMap.orthogonalGroup.coe_mul_apply, splitEvenSwap_mul_self]
    rfl
  have hq (v : V) : q ((splitEvenSwap R j : V ≃ₗ[R] V) v) = q v :=
    QuadraticMap.mem_orthogonalGroup_iff.mp (splitEvenSwap R j).property v
  have hinv : Function.Involutive (mixedSwapLinearMap j ε) := fun v ↦ by
    have h₁ : (1 - ε) * (1 - ε) = 1 - ε := by linear_combination hε.eq
    have h₂ : (1 - ε) * ε = 0 := by linear_combination -hε.eq
    have h₃ : ε * (1 - ε) = 0 := by linear_combination -hε.eq
    simp only [mixedSwapLinearMap_apply, map_add, map_smul, hss, smul_add, smul_smul, h₁, h₂, h₃,
      hε.eq, zero_smul, add_zero, zero_add]
    rw [← add_smul, sub_add_cancel, one_smul]
  ⟨LinearEquiv.ofInvolutive _ hinv,
    QuadraticMap.mem_orthogonalGroup_iff.mpr fun v ↦ by
      rw [LinearEquiv.coe_ofInvolutive, mixedSwapLinearMap_apply,
        QuadraticMap.map_add (q : V → R), QuadraticMap.map_smul, QuadraticMap.map_smul,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hq, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      linear_combination (2 * q v - QuadraticMap.polar q v ((splitEvenSwap R j : V ≃ₗ[R] V) v)) *
        hε.eq⟩

/-- The mixture of the identity and the swap `sⱼ` along `ε` is `v ↦ (1 - ε) v + ε sⱼ(v)`. -/
theorem splitEvenMixedSwap_apply (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) (v : V) :
    (splitEvenMixedSwap j hε : V ≃ₗ[R] V) v =
      (1 - ε) • v + ε • (splitEvenSwap R j : V ≃ₗ[R] V) v := by
  rw [splitEvenMixedSwap]
  exact mixedSwapLinearMap_apply j ε v

/-! ### The Dickson invariant -/

variable [NeZero n]

/-- **The Dickson invariant** of an orthogonal automorphism `g` of the split even form
`q = TauCeti.splitEvenForm R n`, for `n ≥ 1`. The automorphism `CliffordAlgebra.evenEquivOfIsometry`
of `g` preserves the centre `R (1 - z) ⊕ R z` of the even Clifford algebra
(`TauCeti.splitEvenProdEquivCenterEven`), and `g(z) = d (1 - z) + (1 - d) z`
(`TauCeti.evenEquivOfIsometry_splitEvenCentralIdempotent`); the Dickson invariant is the
coefficient `d`. It is an idempotent of `R`, the locus where `g` exchanges the two central
idempotents (Conrad's `D_q(g) = 1`). -/
noncomputable def splitEvenDickson (g : QuadraticMap.orthogonalGroup (splitEvenForm R n)) : R :=
  ((splitEvenProdEquivCenterEven R n).symm
    ⟨evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
        (splitEvenCentralIdempotent R n),
      MulEquivClass.apply_mem_center _ splitEvenCentralIdempotent_mem_center⟩).1

/-- **The Dickson invariant is determined by the image of `z`**: if `g(z) = a (1 - z) + b z`, then
the Dickson invariant of `g` is `a`. -/
theorem splitEvenDickson_eq_of_evenEquivOfIsometry
    {g : QuadraticMap.orthogonalGroup (splitEvenForm R n)} {a b : R}
    (h : evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
        (splitEvenCentralIdempotent R n) =
      a • (1 - splitEvenCentralIdempotent R n) + b • splitEvenCentralIdempotent R n) :
    splitEvenDickson g = a := by
  have hab : (splitEvenProdEquivCenterEven R n).symm
      ⟨evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
          (splitEvenCentralIdempotent R n),
        MulEquivClass.apply_mem_center _ splitEvenCentralIdempotent_mem_center⟩ = (a, b) := by
    rw [AlgEquiv.symm_apply_eq]
    exact Subtype.ext (h.trans (coe_splitEvenProdEquivCenterEven_apply (a, b)).symm)
  rw [splitEvenDickson, hab]

/-- **An orthogonal automorphism acts on the centre through its Dickson invariant**:
`g(z) = d (1 - z) + (1 - d) z` in the even Clifford algebra, where `d` is the Dickson invariant
of `g`. -/
theorem evenEquivOfIsometry_splitEvenCentralIdempotent
    (g : QuadraticMap.orthogonalGroup (splitEvenForm R n)) :
    evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g)
        (splitEvenCentralIdempotent R n) =
      splitEvenDickson g • (1 - splitEvenCentralIdempotent R n) +
        (1 - splitEvenDickson g) • splitEvenCentralIdempotent R n := by
  set e := QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g
  set p := (splitEvenProdEquivCenterEven R n).symm
    ⟨evenEquivOfIsometry e (splitEvenCentralIdempotent R n),
      MulEquivClass.apply_mem_center _ splitEvenCentralIdempotent_mem_center⟩
  have hp : evenEquivOfIsometry e (splitEvenCentralIdempotent R n) =
      p.1 • (1 - splitEvenCentralIdempotent R n) + p.2 • splitEvenCentralIdempotent R n := by
    have h := congrArg Subtype.val ((splitEvenProdEquivCenterEven R n).apply_symm_apply
      ⟨evenEquivOfIsometry e (splitEvenCentralIdempotent R n),
        MulEquivClass.apply_mem_center _ splitEvenCentralIdempotent_mem_center⟩)
    rw [coe_splitEvenProdEquivCenterEven_apply] at h
    exact h.symm
  -- The anticommutator with the vector `f₀ = (0, δ₀)` forces the two coefficients to add up to `1`.
  have h2 : p.2 = 1 - p.1 := by
    have hflip := equivOfIsometry_mul_ι_add e (0, Pi.single (0 : Fin n) 1)
    rw [← coe_evenEquivOfIsometry_apply, hp, Subalgebra.coe_add, Subalgebra.coe_smul,
      Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_one,
      smul_one_sub_add_smul_mul_ι_add] at hflip
    rw [eq_sub_iff_add_eq, add_comm, ← sub_eq_zero]
    exact eq_zero_of_smul_ι_single_eq_zero (by rw [sub_smul, one_smul, hflip, sub_self])
  rw [hp, h2]
  rfl

/-- The Dickson invariant is an idempotent. -/
theorem isIdempotentElem_splitEvenDickson
    (g : QuadraticMap.orthogonalGroup (splitEvenForm R n)) :
    IsIdempotentElem (splitEvenDickson g) := by
  set d := splitEvenDickson g
  have hmem : ∀ a b : R, a • (1 - splitEvenCentralIdempotent R n) +
      b • splitEvenCentralIdempotent R n = (splitEvenProdEquivCenterEven R n (a, b) : even q) :=
    fun a b ↦ (coe_splitEvenProdEquivCenterEven_apply (a, b)).symm
  have hi := isIdempotentElem_splitEvenCentralIdempotent.map
    (evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g))
  rw [IsIdempotentElem, evenEquivOfIsometry_splitEvenCentralIdempotent, hmem,
    ← Subalgebra.coe_mul, ← map_mul, Subtype.coe_inj,
    (splitEvenProdEquivCenterEven R n).injective.eq_iff, Prod.mk_mul_mk, Prod.mk.injEq] at hi
  exact hi.1

/-- **The Dickson invariant is a homomorphism to `ℤ/2ℤ`**: the Dickson invariant of a product is
the exclusive or `d(g) + d(h) - 2 d(g) d(h)` of the Dickson invariants. -/
theorem splitEvenDickson_mul (g h : QuadraticMap.orthogonalGroup (splitEvenForm R n)) :
    splitEvenDickson (g * h) =
      splitEvenDickson g + splitEvenDickson h - 2 * splitEvenDickson g * splitEvenDickson h := by
  apply splitEvenDickson_eq_of_evenEquivOfIsometry
    (b := 1 - (splitEvenDickson g + splitEvenDickson h -
      2 * splitEvenDickson g * splitEvenDickson h))
  rw [orthogonalGroupEquivIsometryEquiv_mul, ← evenEquivOfIsometry_trans, AlgEquiv.trans_apply,
    evenEquivOfIsometry_splitEvenCentralIdempotent, map_add, map_smul, map_smul, map_sub, map_one,
    evenEquivOfIsometry_splitEvenCentralIdempotent]
  module

/-- The identity has Dickson invariant `0`. -/
@[simp]
theorem splitEvenDickson_one : splitEvenDickson (1 : QuadraticMap.orthogonalGroup q) = 0 := by
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 1)
  have h : QuadraticMap.orthogonalGroupEquivIsometryEquiv q 1 =
      QuadraticMap.IsometryEquiv.refl q :=
    DFunLike.ext _ _ fun v ↦ by simp
  rw [h, evenEquivOfIsometry_refl, AlgEquiv.coe_refl, id_eq, zero_smul, zero_add, one_smul]

/-! ### Base change, swaps and mixtures -/

/-- **The Dickson invariant is compatible with base change.** Let `S` be an `R`-algebra, `g` an
orthogonal automorphism of the split form over `R` and `h` one over `S` such that
`(g v)_S = h (v_S)` for every vector `v`, where `v ↦ v_S` is `TauCeti.splitEvenSpaceBaseChange`.
Then the Dickson invariant of `h` is the image of that of `g`. -/
theorem splitEvenDickson_of_splitEvenSpaceBaseChange {S : Type*} [CommRing S] [Algebra R S]
    (g : QuadraticMap.orthogonalGroup (splitEvenForm R n))
    (h : QuadraticMap.orthogonalGroup (splitEvenForm S n))
    (hgh : ∀ v, splitEvenSpaceBaseChange R S n ((g : V ≃ₗ[R] V) v) =
      (h : SplitEvenSpace S n ≃ₗ[S] SplitEvenSpace S n) (splitEvenSpaceBaseChange R S n v)) :
    splitEvenDickson h = algebraMap R S (splitEvenDickson g) := by
  -- Base change intertwines the two automorphisms of the even Clifford algebras.
  have hcomm : (splitEvenEvenBaseChange R S n).comp
        (evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ g) :
          even q →ₐ[R] even q) =
      ((evenEquivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ h) :
          even (splitEvenForm S n) →ₐ[S] even (splitEvenForm S n)).restrictScalars R).comp
        (splitEvenEvenBaseChange R S n) := by
    refine even.algHom_ext q (EvenHom.ext (LinearMap.ext₂ fun m₁ m₂ ↦ ?_))
    simp only [EvenHom.compr₂_bilin, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
      evenEquivOfIsometry_ι, splitEvenEvenBaseChange_ι,
      QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv, hgh]
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 1 - algebraMap R S (splitEvenDickson g))
  have hz := congrArg (fun f ↦ f (splitEvenCentralIdempotent R n)) hcomm
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.coe_restrictScalars',
    splitEvenEvenBaseChange_splitEvenCentralIdempotent] at hz
  rw [← hz, evenEquivOfIsometry_splitEvenCentralIdempotent, map_add, map_smul, map_smul, map_sub,
    map_one, splitEvenEvenBaseChange_splitEvenCentralIdempotent, ← algebraMap_smul S,
    ← algebraMap_smul S (1 - splitEvenDickson g), map_sub, map_one]

/-- **The swap of a hyperbolic pair has Dickson invariant `1`**: it exchanges the central
idempotents `z` and `1 - z` of the even Clifford algebra. -/
theorem splitEvenDickson_splitEvenSwap (j : Fin n) :
    splitEvenDickson (splitEvenSwap R j) = 1 := by
  set φ : CliffordAlgebra q →ₐ[R] CliffordAlgebra q :=
    (equivOfIsometry
      (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ (splitEvenSwap R j))).toAlgHom
  have hι (v : V) : φ (ι q v) = ι q ((splitEvenSwap R j : V ≃ₗ[R] V) v) := by
    simp only [φ, AlgEquiv.coe_toAlgHom, equivOfIsometry_ι,
      QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv]
  have hz := φ.map_splitEvenCentralIdempotent_of_swap (j := j)
    (by rw [map_mul, hι, hι, splitEvenSwap_apply_single, splitEvenSwap_apply_proj])
    (fun i hi ↦ by simp only [map_mul, hι, splitEvenSwap_apply]; simp [hi, Ne.symm hi])
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 0)
  apply Subtype.ext
  rw [coe_evenEquivOfIsometry_apply]
  simp only [φ, AlgEquiv.coe_toAlgHom] at hz
  simp [hz]

/-- **The mixture of the identity and a swap along `ε` has Dickson invariant `ε`.** -/
theorem splitEvenDickson_splitEvenMixedSwap (j : Fin n) {ε : R} (hε : IsIdempotentElem ε) :
    splitEvenDickson (splitEvenMixedSwap j hε) = ε := by
  have hε' : ε * (1 - ε) = 0 := hε.mul_one_sub_self
  -- The automorphism of the mixture is the same mixture of the identity and the automorphism of
  -- the swap.
  have hmix (x : CliffordAlgebra q) :
      equivOfIsometry (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ (splitEvenMixedSwap j hε))
          x =
        (1 - ε) • x + ε • equivOfIsometry
          (QuadraticMap.orthogonalGroupEquivIsometryEquiv _ (splitEvenSwap R j)) x := by
    induction x using CliffordAlgebra.induction with
    | algebraMap r => simp only [AlgEquiv.commutes, ← add_smul, sub_add_cancel, one_smul]
    | ι v =>
      simp only [equivOfIsometry_ι, QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv,
        splitEvenMixedSwap_apply, map_add, map_smul]
    | mul x y hx hy =>
      rw [map_mul, map_mul, hx, hy]
      simp only [add_mul, mul_add, smul_mul_smul_comm]
      rw [show (1 - ε) * ε = 0 by rw [mul_comm, hε'], hε', hε.one_sub.eq, hε.eq, zero_smul,
        zero_smul, add_zero, zero_add]
    | add x y hx hy => rw [map_add, map_add, hx, hy]; module
  apply splitEvenDickson_eq_of_evenEquivOfIsometry (b := 1 - ε)
  apply Subtype.ext
  rw [coe_evenEquivOfIsometry_apply, hmix, ← coe_evenEquivOfIsometry_apply,
    evenEquivOfIsometry_splitEvenCentralIdempotent, splitEvenDickson_splitEvenSwap]
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Subalgebra.coe_sub, Subalgebra.coe_one]
  module

end TauCeti
