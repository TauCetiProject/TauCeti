/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.TopCoinvariants.Product
public import TauCeti.RingTheory.MilnorK.Basic
import TauCeti.RingTheory.MilnorK.Exchange

/-!
# The top homology of the complex of frames and Milnor K-theory

Let `F` be a field for which tuples of vectors of `Fⁿ` in general position have common extensions
(`TauCeti.HasGeneralPositionVector`): an infinite field, or any field if `n ≤ 1`. Then the
coinvariants `Sₙ(F)` of the top homology of the complex of frames of `Fⁿ` are presented by the
classes `⟨a₁, …, aₙ⟩` with the exchange relation (`TauCeti.topFrameCoinvariantsLift`). The
Milnor symbols `{a₁, …, aₙ}` satisfy the same relation
(`TauCeti.MilnorK.symbol_ofFn_mul_sub_symbol_ofFn`), so there is a homomorphism
`Sₙ(F) → K_nᴹ(F)` with `⟨a₁, …, aₙ⟩ ↦ {a₁, …, aₙ}`, and it is onto. For `n = 1` it is the
identification of both sides with `Fˣ`, but for even `n ≠ 0` it kills the nonzero class `⟨1, …, 1⟩`.

These homomorphisms turn the product induced by the direct sum of frames
(`TauCeti.topFrameCoinvariantsMul`) into that of Milnor K-theory. Indeed, if `v` is a vector with
unit coordinates `aᵢ` in each of the bases `Aᵢ` occurring in a cycle `∑ cᵢ Aᵢ`, the class of the
cycle is sent to `(-1)ⁿ ∑ cᵢ {aᵢ}`, and for a product of two cycles the direct sum of two such
vectors can be used. If `F` is infinite, they thus form a ring homomorphism `⨁ₙ Sₙ(F) → K^M(F)`.

## Main definitions

* `TauCeti.topFrameCoinvariantsToMilnorK F n`: the homomorphism `Sₙ(F) → K_nᴹ(F)`.
* `TauCeti.topFrameCoinvariantsToMilnorKRingHom F`: the ring homomorphism `⨁ₙ Sₙ(F) → K^M(F)`.

## Main results

* `TauCeti.eq_topFrameCoinvariantsToMilnorK`: it is the only additive map sending `⟨a₁, …, aₙ⟩` to
  `{a₁, …, aₙ}`.
* `TauCeti.topFrameCoinvariantsToMilnorK_surjective`: it is surjective.
* `TauCeti.topFrameCoinvariantsToMilnorK_one`: its value for `n = 1`.
* `TauCeti.not_injective_topFrameCoinvariantsToMilnorK`: it is not injective for even `n ≠ 0`.
* `TauCeti.coe_topFrameCoinvariantsToMilnorK_mk`: its value on the class of a cycle.
* `TauCeti.coe_topFrameCoinvariantsToMilnorK_mul`: multiplicativity.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti

variable (F : Type*) [Field F] (n : ℕ) [HasGeneralPositionVector F (Fin n)]

/-- The homomorphism `Sₙ(F) → K_nᴹ(F)` from the coinvariants of the top homology of the complex of
frames of `Fⁿ`, for an infinite field `F` or `n ≤ 1`, sending `⟨a₁, …, aₙ⟩` to the symbol
`{a₁, …, aₙ}`. -/
def topFrameCoinvariantsToMilnorK : topFrameCoinvariants ℤ F n →+ MilnorK.degree F n :=
  (topFrameCoinvariantsLift
    (fun a ↦ (⟨_, MilnorK.symbol_ofFn_mem_degree a⟩ : MilnorK.degree F n)) fun a l u hu ↦
      Subtype.ext (by simpa using MilnorK.symbol_ofFn_mul_sub_symbol_ofFn a l u hu)).toAddMonoidHom

variable {F n}

@[simp]
theorem coe_topFrameCoinvariantsToMilnorK_topFrameClass (a : Fin n → Fˣ) :
    (topFrameCoinvariantsToMilnorK F n (topFrameClass ℤ a) : MilnorK F) =
      MilnorK.symbol (List.ofFn a) := by
  simp [topFrameCoinvariantsToMilnorK]

/-- `TauCeti.topFrameCoinvariantsToMilnorK` is the only additive map which sends each class
`⟨a₁, …, aₙ⟩` to the symbol `{a₁, …, aₙ}`. -/
theorem eq_topFrameCoinvariantsToMilnorK {f : topFrameCoinvariants ℤ F n →+ MilnorK.degree F n}
    (hf : ∀ a, (f (topFrameClass ℤ a) : MilnorK F) = MilnorK.symbol (List.ofFn a)) :
    f = topFrameCoinvariantsToMilnorK F n :=
  topFrameCoinvariants_addHom_ext fun a ↦ Subtype.ext (by simp [hf])

variable (F n) in
/-- The homomorphism `Sₙ(F) → K_nᴹ(F)` is surjective. -/
theorem topFrameCoinvariantsToMilnorK_surjective :
    Function.Surjective (topFrameCoinvariantsToMilnorK F n) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, -, hy⟩ := MilnorK.surjOn_degree_of_symbol_mem_image
    ((MilnorK.degree F n).subtype.toAddMonoidHom.comp (topFrameCoinvariantsToMilnorK F n))
    (A := ⊤) (n := n) (fun l hl ↦ by
      subst hl
      exact ⟨topFrameClass ℤ l.get, trivial, by simp⟩) hx
  exact ⟨y, Subtype.ext hy⟩

/-- For `n = 1` the homomorphism `Sₙ(F) → K_nᴹ(F)` is the identification of both sides with the
units of `F`. -/
theorem topFrameCoinvariantsToMilnorK_one (x : topFrameCoinvariants ℤ F 1) :
    topFrameCoinvariantsToMilnorK F 1 x =
      MilnorK.degreeOneEquiv (topFrameCoinvariantsOneEquiv F x) := by
  suffices topFrameCoinvariantsToMilnorK F 1 = MilnorK.degreeOneEquiv.toAddMonoidHom.comp
      (topFrameCoinvariantsOneEquiv F).toAddMonoidHom from DFunLike.congr_fun this x
  refine topFrameCoinvariants_addHom_ext fun a ↦ Subtype.ext ?_
  simp

/-- For even `n ≠ 0` the homomorphism `Sₙ(F) → K_nᴹ(F)` is not injective: it sends the nonzero class
`⟨1, …, 1⟩` to `{1, …, 1} = 0`. -/
theorem not_injective_topFrameCoinvariantsToMilnorK (hn : Even n) (h0 : n ≠ 0) :
    ¬ Function.Injective (topFrameCoinvariantsToMilnorK F n) := fun h ↦ by
  refine topFrameClass_ne_zero (k := ℤ) (R := F) hn 1 (h (Subtype.ext ?_))
  rw [coe_topFrameCoinvariantsToMilnorK_topFrameClass, map_zero]
  simp [Pi.one_def, h0]

/-! ### Multiplicativity -/

/-- Every class in the coinvariants comes from a cycle `∑ cᵢ Aᵢ` for which some vector has units
`aᵢ` as coordinates in the basis of the columns of each `Aᵢ`. -/
private theorem exists_eq_mk_and_mulVec_eq (x : topFrameCoinvariants ℤ F n) :
    ∃ (y : topFrameHomology ℤ F n) (s : Finset ((generalPositionSystem F (Fin n)).carrier n))
      (c : (generalPositionSystem F (Fin n)).carrier n → ℤ)
      (a : (generalPositionSystem F (Fin n)).carrier n → Fin n → Fˣ) (v : Fin n → F),
      Representation.Coinvariants.mk _ y = x ∧
      (topFrameHomologyι ℤ F n).hom y = ∑ A ∈ s, MonoidAlgebra.single A (c A) ∧
      ∀ A ∈ s, (A : Matrix (Fin n) (Fin n) F).mulVec (fun i ↦ (a A i : F)) = v := by
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  let z : MonoidAlgebra ℤ ((generalPositionSystem F (Fin n)).carrier n) :=
    (topFrameHomologyι ℤ F n).hom y
  obtain ⟨v, a, ha⟩ := exists_forall_mulVec_eq z.coeff.support
  exact ⟨y, z.coeff.support, z.coeff, a, v, rfl, (MonoidAlgebra.sum_coeff_single z).symm, ha⟩

/-- If each `aᵢ` consists of units which are the coordinates of one and the same vector `v` in the
basis of the columns of `Aᵢ`, then the homomorphism `Sₙ(F) → K_nᴹ(F)` sends the class of a cycle
`∑ cᵢ Aᵢ` to `(-1)ⁿ ∑ cᵢ {aᵢ}`. -/
theorem coe_topFrameCoinvariantsToMilnorK_mk {x : topFrameHomology ℤ F n} {ι : Type*}
    {s : Finset ι} {c : ι → ℤ} {A : ι → (generalPositionSystem F (Fin n)).carrier n}
    (hx : (topFrameHomologyι ℤ F n).hom x = ∑ i ∈ s, MonoidAlgebra.single (A i) (c i))
    {a : ι → Fin n → Fˣ} {v : Fin n → F}
    (ha : ∀ i ∈ s, (A i : Matrix (Fin n) (Fin n) F).mulVec (fun j ↦ (a i j : F)) = v) :
    (topFrameCoinvariantsToMilnorK F n (Representation.Coinvariants.mk _ x) : MilnorK F) =
      (-1 : ℤ) ^ n • ∑ i ∈ s, c i • MilnorK.symbol (List.ofFn (a i)) := by
  rw [mk_eq_sum_smul_topFrameClass ℤ hx ha]
  simp [topFrameCoinvariantsToMilnorK]

/-- **The homomorphisms `Sₙ(F) → K_nᴹ(F)` are multiplicative**: they send Suslin's product, induced
by the direct sum of frames, to the product of Milnor K-theory. -/
theorem coe_topFrameCoinvariantsToMilnorK_mul {m : ℕ} [HasGeneralPositionVector F (Fin m)]
    [HasGeneralPositionVector F (Fin (n + m))] (x : topFrameCoinvariants ℤ F n)
    (y : topFrameCoinvariants ℤ F m) :
    (topFrameCoinvariantsToMilnorK F (n + m) (topFrameCoinvariantsMul ℤ F n m x y) : MilnorK F) =
      topFrameCoinvariantsToMilnorK F n x * topFrameCoinvariantsToMilnorK F m y := by
  obtain ⟨x, s, c, a, v, rfl, hx, ha⟩ := exists_eq_mk_and_mulVec_eq x
  obtain ⟨y, t, d, b, w, rfl, hy, hb⟩ := exists_eq_mk_and_mulVec_eq y
  rw [topFrameCoinvariantsMul_mk_mk_eq_sum hx hy ha hb, coe_topFrameCoinvariantsToMilnorK_mk hx ha,
    coe_topFrameCoinvariantsToMilnorK_mk hy hb]
  simp only [topFrameCoinvariantsToMilnorK, LinearMap.toAddMonoidHom_coe, map_smul, map_zsmul,
    map_sum, topFrameCoinvariantsLift_topFrameClass, AddSubgroupClass.coe_zsmul,
    AddSubmonoidClass.coe_finsetSum, List.ofFn_fin_append, MilnorK.symbol_append,
    smul_mul_smul_comm, Finset.sum_mul_sum, pow_add]

/-- **The ring homomorphism** `⨁ₙ Sₙ(F) → K^M(F)` from Suslin's graded ring to Milnor K-theory, for
an infinite field `F`, sending `⟨a₁, …, aₙ⟩` to the symbol `{a₁, …, aₙ}`. -/
def topFrameCoinvariantsToMilnorKRingHom (F : Type*) [Field F]
    [∀ n, HasGeneralPositionVector F (Fin n)] :
    (⨁ n, topFrameCoinvariants ℤ F n) →+* MilnorK F :=
  DirectSum.toSemiring
    (fun n ↦ (MilnorK.degree F n).subtype.toAddMonoidHom.comp (topFrameCoinvariantsToMilnorK F n))
    (by simp [topFrameCoinvariants_gOne_def, topFrameCoinvariantsOne_eq_topFrameClass ℤ ![]])
    fun x y ↦ by simp [topFrameCoinvariants_gMul_def, coe_topFrameCoinvariantsToMilnorK_mul]

omit [HasGeneralPositionVector F (Fin n)] in
@[simp]
theorem topFrameCoinvariantsToMilnorKRingHom_of [∀ n, HasGeneralPositionVector F (Fin n)]
    (x : topFrameCoinvariants ℤ F n) :
    topFrameCoinvariantsToMilnorKRingHom F (DirectSum.of (topFrameCoinvariants ℤ F) n x) =
      topFrameCoinvariantsToMilnorK F n x :=
  DirectSum.toSemiring_of ..

end TauCeti
