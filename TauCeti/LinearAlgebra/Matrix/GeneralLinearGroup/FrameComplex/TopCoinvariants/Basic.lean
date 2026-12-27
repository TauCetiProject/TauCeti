/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.GeneralPosition
public import Mathlib.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants

/-!
# The coinvariants of the top homology of the complex of frames

Let `R` be a commutative ring. The augmented complex of unimodular frames of `Rⁿ`, with
`GL_n(R)` acting, ends in degree `n`, and for the rings considered here its homology is
concentrated there (`TauCeti.frameSystem_chainComplex_exactAt_of_lt`). This file studies this top
homology `TauCeti.topFrameHomology k R n` and its coinvariants
`TauCeti.topFrameCoinvariants k R n`, for which Suslin writes `Sₙ(R)` when `k = ℤ`. When `k` and
`R` lie in the same universe, Mathlib's `groupHomology.H0Iso` identifies the coinvariants with the
zeroth homology `H₀(GL_n(R), -)`.

The faces of an `(n + 1)`-tuple in general position are frames, and their alternating sum is a cycle
of the complex of frames. The class `⟨a₁, …, aₙ⟩`, `TauCeti.topFrameClass k a`, is that of the
cycle of `(e₁, …, eₙ, ∑ aᵢ eᵢ)`. The classes satisfy Suslin's exchange relation

`⟨l₁ a₁, …, lₙ aₙ⟩ - ⟨a₁, …, aₙ⟩ = ∑ᵢ (-1) ^ (n + i) ⟨a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ⟩`,

where the `i`-th entry `aᵢ (lᵢ - lᵢ)` is omitted from the `i`-th term, whenever the `lᵢ` and their
differences are units. Over a ring with finitely many maximal ideals and infinite residue fields,
for instance an infinite field, the classes generate the coinvariants and these are all the
relations: the complex of tuples in general position is exact and continues the complex of frames,
so its terms in degrees `n + 1` and `n + 2` present the top homology, and taking coinvariants is
right exact.

## Main definitions

* `TauCeti.topFrameHomology k R n`: the degree-`n` homology of the complex of frames of `Rⁿ`, as a
  representation of `GL_n(R)`.
* `TauCeti.topFrameBoundary k R n`: the map sending an `(n + 1)`-tuple in general position to the
  class of the alternating sum of its faces.
* `TauCeti.topFrameCoinvariants k R n`: the coinvariants of the top homology.
* `TauCeti.topFrameClass k a`: the class `⟨a₁, …, aₙ⟩`.
* `TauCeti.topFrameCoinvariantsLift f hf`: the linear map out of the coinvariants sending `⟨a⟩` to
  `f a`, for a function `f` which satisfies the exchange relation.
* `TauCeti.topFrameCoinvariantsZeroEquiv`, `TauCeti.topFrameCoinvariantsOneEquiv`: the
  coinvariants are `k` for `n = 0`, and `Rˣ` written additively for `n = 1` and `k = ℤ`.

## Main results

* `TauCeti.topFrameClass_mul_sub_topFrameClass`: the exchange relation, over every commutative ring.
* `TauCeti.topFrameBoundary_surjective`, `TauCeti.exact_d_topFrameBoundary`: the presentation of the
  top homology by tuples in general position.
* `TauCeti.span_range_topFrameClass`: the classes `⟨a⟩` generate the coinvariants, so that
  linear maps (`TauCeti.topFrameCoinvariants_hom_ext`) and, for `k = ℤ`, additive maps
  (`TauCeti.topFrameCoinvariants_addHom_ext`) are determined by their values on them.

* `TauCeti.topFrameClass_ne_zero`: the classes `⟨a₁, …, aₙ⟩` are nonzero for even `n`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

namespace TauCeti

universe u w

/-- The alternating sum of the faces of an `(n + 2)`-tuple, the last two faces split off, vanishes
exactly when the difference of these two is the signed sum of the others. -/
private theorem sum_add_smul_add_smul_eq_zero_iff {M : Type*} [AddCommGroup M] {n : ℕ}
    (T : Fin n → M) (x y : M) :
    ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • T i + (-1 : ℤ) ^ n • y + (-1 : ℤ) ^ (n + 1) • x = 0 ↔
      y - x = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) • T i := by
  simp only [pow_add _ (n + 1), mul_smul, ← Finset.smul_sum]
  generalize ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • T i = s
  obtain hn | hn := neg_one_pow_eq_or ℤ n <;> simp only [pow_succ, hn] <;> grind

section Class

variable (k : Type w) [CommRing k] (R : Type u) [CommRing R] (n : ℕ)

/-- The **top homology of the complex of frames** of `Rⁿ`, in degree `n`, as a representation of
`GL_n(R)`. -/
abbrev topFrameHomology : Rep.{max w u} k (GL (Fin n) R) :=
  ((frameSystem R (Fin n)).chainComplex k).homology n

/-- The **coinvariants of the top homology of the complex of frames** of `Rⁿ`. For `k = ℤ` this is
Suslin's group `Sₙ(R)`. -/
abbrev topFrameCoinvariants : Type _ :=
  (topFrameHomology k R n).ρ.Coinvariants

/-- The frame complex and the complex of tuples in general position have the same cycles in degree
`n`, since they agree in degrees `≤ n`. -/
private instance isIso_cyclesMap :
    IsIso (HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
      (frameSystem_carrier_subset (R := R) (m := Fin n))) n) :=
  ShortComplex.isIso_cyclesMap_of_isIso_of_mono' _
    (ColumnSystem.isIso_chainComplexInclusion_f k _
      (generalPositionSystem_carrier_of_le (by simp)).symm)
    (ColumnSystem.mono_chainComplexInclusion_f k _ _)

/-- The map sending an `(n + 1)`-tuple of vectors of `Rⁿ` in general position to the class of the
alternating sum of its faces, a cycle of the complex of frames; see
`TauCeti.topFrameBoundary_hom_single`. -/
def topFrameBoundary :
    Rep.ofMulAction k (GL (Fin n) R) ((generalPositionSystem R (Fin n)).carrier (n + 1)) ⟶
      topFrameHomology k R n :=
  ((generalPositionSystem R (Fin n)).chainComplexXIso k (n + 1)).inv ≫
    ((generalPositionSystem R (Fin n)).chainComplex k).toCycles (n + 1) n ≫
      inv (HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
        (frameSystem_carrier_subset (R := R) (m := Fin n))) n) ≫
        ((frameSystem R (Fin n)).chainComplex k).homologyπ n

variable {R n} in
/-- `TauCeti.topFrameBoundary` sends a tuple `A` in general position to the homology class of every
cycle `z` of frames which is the alternating sum of the faces of `A`. -/
theorem topFrameBoundary_hom_single (A : (generalPositionSystem R (Fin n)).carrier (n + 1))
    (z : ((frameSystem R (Fin n)).chainComplex k).cycles n)
    (hz : (ColumnSystem.inclusionHom k (frameSystem_carrier_subset (R := R) (m := Fin n)) n).hom
      (((frameSystem R (Fin n)).chainComplexXIso k n).hom.hom
        ((((frameSystem R (Fin n)).chainComplex k).iCycles n).hom z)) =
          ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) •
            MonoidAlgebra.single (ColumnSystem.face _ i A) 1) :
    (topFrameBoundary k R n).hom (MonoidAlgebra.single A 1) =
      (((frameSystem R (Fin n)).chainComplex k).homologyπ n).hom z := by
  let D := generalPositionSystem R (Fin n)
  let ι := ColumnSystem.chainComplexInclusion k (frameSystem_carrier_subset (R := R) (m := Fin n))
  have h₁ : (D.chainComplexXIso k (n + 1)).inv ≫ (D.chainComplex k).toCycles (n + 1) n ≫
      (D.chainComplex k).iCycles n = D.d k n ≫ (D.chainComplexXIso k n).inv := by simp
  have h₂ : HomologicalComplex.cyclesMap ι n ≫ (D.chainComplex k).iCycles n =
      ((frameSystem R (Fin n)).chainComplex k).iCycles n ≫
        ((frameSystem R (Fin n)).chainComplexXIso k n).hom ≫
          ColumnSystem.inclusionHom k frameSystem_carrier_subset n ≫
            (D.chainComplexXIso k n).inv := by
    rw [HomologicalComplex.cyclesMap_i, ColumnSystem.chainComplexInclusion_f]
  -- `z` and the boundary of `A` are the same cycle of tuples in general position
  have hz' : ((D.chainComplex k).toCycles (n + 1) n).hom
      ((D.chainComplexXIso k (n + 1)).inv.hom (MonoidAlgebra.single A 1)) =
        (HomologicalComplex.cyclesMap ι n).hom z := by
    refine (Rep.mono_iff_injective ((D.chainComplex k).iCycles n)).1 inferInstance ?_
    refine (congrArg (fun f ↦ f.hom (MonoidAlgebra.single A 1)) h₁).trans
      (.trans ?_ (congrArg (fun f ↦ f.hom z) h₂).symm)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
    rw [hz, ColumnSystem.d_hom_single]
  rw [topFrameBoundary]
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  refine (congrArg _ (congrArg _ hz')).trans ?_
  exact congrArg (fun f ↦ f.hom z) (IsIso.hom_inv_id_assoc (HomologicalComplex.cyclesMap ι n)
    (((frameSystem R (Fin n)).chainComplex k).homologyπ n))

/-- The boundary of an `(n + 2)`-tuple in general position has trivial class. -/
@[reassoc (attr := simp)]
theorem d_comp_topFrameBoundary :
    (generalPositionSystem R (Fin n)).d k (n + 1) ≫ topFrameBoundary k R n = 0 := by
  have h := ((generalPositionSystem R (Fin n)).chainComplex k).d_toCycles (n + 2) (n + 1) n
  rw [ColumnSystem.chainComplex_d, Category.assoc, Category.assoc] at h
  rw [topFrameBoundary, ← cancel_epi ((generalPositionSystem R (Fin n)).chainComplexXIso k _).hom,
    reassoc_of% h, zero_comp, comp_zero]

variable {R n}

/-- The class `⟨a₁, …, aₙ⟩` in the coinvariants of the top homology of the complex of frames of
`Rⁿ`: that of the alternating sum of the faces of `(e₁, …, eₙ, ∑ aᵢ eᵢ)`. -/
def topFrameClass (a : Fin n → Rˣ) : topFrameCoinvariants k R n :=
  Representation.Coinvariants.mk _
    ((topFrameBoundary k R n).hom (MonoidAlgebra.single (standardGeneralPosition a) 1))

/-- The class of the alternating sum of the faces of an `(n + 1)`-tuple in general position is
`⟨a₁, …, aₙ⟩`, for `aᵢ` the coordinates of its last vector in the basis formed by the others. -/
theorem mk_topFrameBoundary_hom_single
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) (r : k) :
    (Representation.Coinvariants.mk (topFrameHomology k R n).ρ
      ((topFrameBoundary k R n).hom (MonoidAlgebra.single A r)) : topFrameCoinvariants k R n) =
      r • topFrameClass k (generalPositionCoord A) := by
  obtain ⟨g, hg⟩ := exists_smul_standardGeneralPosition_generalPositionCoord_eq A
  have hr : (MonoidAlgebra.single A r : MonoidAlgebra k _) = r • MonoidAlgebra.single A 1 := by
    simp
  rw [hr, map_smul, map_smul]
  conv_lhs => rw [← hg, Rep.ofMulAction_hom_single_smul, Representation.Coinvariants.mk_self_apply]
  rw [topFrameClass]

/-- **The exchange relation** (Suslin). Let `a` and `l` be `n`-tuples of units of a commutative ring
such that `lₖ - lᵢ` is a unit for `k ≠ i`. Then
`⟨l₁ a₁, …, lₙ aₙ⟩ - ⟨a₁, …, aₙ⟩ = ∑ᵢ (-1) ^ (n + i) ⟨a₁ (l₁ - lᵢ), …, aₙ (lₙ - lᵢ), lᵢ⟩`,
where the `i`-th entry `aᵢ (lᵢ - lᵢ)` is omitted from the `i`-th term and `i` runs from `1` to `n`.
Here the index `i : Fin n` starts at `0`, which changes the sign to `(-1) ^ (n + 1 + i)`, and
`u i k` is the unit `lₖ - lᵢ`; the values `u i i` do not matter. -/
theorem topFrameClass_mul_sub_topFrameClass (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ)
    (hu : ∀ i k, k ≠ i → (u i k : R) = l k - l i) :
    topFrameClass k (l * a) - topFrameClass k a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i) •
      topFrameClass k (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ)) := by
  obtain ⟨B, h1, h2, h3⟩ := exists_forall_generalPositionCoord_face_eq a l u hu
  have h : ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • topFrameClass k
      (generalPositionCoord (ColumnSystem.face _ i B)) = 0 := by
    have h := congrArg (fun f ↦ (Representation.Coinvariants.mk (topFrameHomology k R n).ρ
      (f.hom (MonoidAlgebra.single B 1)) : topFrameCoinvariants k R n))
      (d_comp_topFrameBoundary k R n)
    simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at h
    rw [ColumnSystem.d_hom_single] at h
    rw [map_sum, map_sum, Rep.zero_hom, Representation.IntertwiningMap.coe_zero, Pi.zero_apply,
      map_zero] at h
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h
    rw [map_zsmul, map_zsmul, mk_topFrameBoundary_hom_single, one_smul]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, h1, h2] at h
  simp only [h3, Fin.val_castSucc, Fin.val_last] at h
  exact (sum_add_smul_add_smul_eq_zero_iff ..).1 h

/-- For `n = 1` the classes are additive: `⟨a b⟩ = ⟨a⟩ + ⟨b⟩`. -/
theorem topFrameClass_singleton_mul (a b : Rˣ) :
    topFrameClass k ![a * b] = topFrameClass k ![a] + topFrameClass k ![b] := by
  have h := topFrameClass_mul_sub_topFrameClass k ![b] ![a] 1
    fun i j h ↦ (h (Subsingleton.elim _ _)).elim
  rw [← sub_eq_iff_eq_add]
  convert h using 1
  · congr 2
    ext i; fin_cases i; simp
  · simp

end Class

section Presentation

variable (k : Type w) [CommRing k] {R : Type u} [CommRing R] {n : ℕ}

section Lift

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- The linear map out of the coinvariants of the chains on `(n + 1)`-tuples in general position
which sends a tuple with coordinates `a` to `f a`. -/
private def generalPositionLift (f : (Fin n → Rˣ) → M) :
    Representation.Coinvariants (Representation.ofMulAction k (GL (Fin n) R)
      ((generalPositionSystem R (Fin n)).carrier (n + 1))) →ₗ[k] M :=
  Representation.Coinvariants.lift _
    ((MonoidAlgebra.basis _ k).constr k fun A ↦ f (generalPositionCoord A))
    fun g ↦ (MonoidAlgebra.basis _ k).ext fun A ↦ by
      rw [LinearMap.comp_apply, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
        ← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis,
        Module.Basis.constr_basis, generalPositionCoord_smul]

private theorem generalPositionLift_mk_single (f : (Fin n → Rˣ) → M)
    (A : (generalPositionSystem R (Fin n)).carrier (n + 1)) :
    generalPositionLift (k := k) f (Representation.Coinvariants.mk _ (MonoidAlgebra.single A 1)) =
      f (generalPositionCoord A) := by
  rw [generalPositionLift, Representation.Coinvariants.lift_mk, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis]

private theorem generalPositionLift_comp_d {f : (Fin n → Rˣ) → M}
    (hf : ∀ (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ),
      (∀ i k, k ≠ i → (u i k : R) = l k - l i) →
        f (l * a) - f a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
          f (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ))) :
    generalPositionLift (k := k) f ∘ₗ Representation.Coinvariants.map _ _
      ((generalPositionSystem R (Fin n)).d k (n + 1)).hom = 0 := by
  refine Representation.Coinvariants.hom_ext ((MonoidAlgebra.basis _ k).ext fun B ↦ ?_)
  obtain ⟨a, l, u, hu, h1, h2, h3⟩ := exists_generalPositionCoord_face_eq B
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.Coinvariants.map_mk,
    MonoidAlgebra.basis_apply, ColumnSystem.d_hom_single]
  simp only [map_sum, map_zsmul, generalPositionLift_mk_single]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, h1, h2]
  simp only [h3, Fin.val_castSucc, Fin.val_last]
  exact (sum_add_smul_add_smul_eq_zero_iff ..).2 (hf a l u hu)

end Lift

variable [Finite (MaximalSpectrum R)] [∀ 𝔪 : MaximalSpectrum R, Infinite (R ⧸ 𝔪.asIdeal)]

variable (R n) in
/-- The top homology of the complex of frames is generated by the classes of the tuples in general
position. -/
theorem topFrameBoundary_surjective : Function.Surjective (topFrameBoundary k R n).hom := by
  have : Epi (((generalPositionSystem R (Fin n)).chainComplex k).toCycles (n + 1) n) :=
    Preadditive.epi_of_isZero_cokernel' _
      (HomologicalComplex.homologyIsCokernel _ (n + 1) n (by simp))
      (generalPositionSystem_chainComplex_exactAt k n).isZero_homology
  rw [← Rep.epi_iff_surjective, topFrameBoundary]
  infer_instance

variable (R n) in
/-- The relations between the classes of the `(n + 1)`-tuples in general position in the top
homology of the complex of frames are generated by the boundaries of the `(n + 2)`-tuples. -/
theorem exact_d_topFrameBoundary [Nontrivial R] : Function.Exact
    ((generalPositionSystem R (Fin n)).d k (n + 1)).hom (topFrameBoundary k R n).hom := by
  have : IsEmpty ((frameSystem R (Fin n)).carrier (n + 1)) := by
    rw [frameSystem_carrier]
    exact isEmpty_unimodularFrames_of_card_lt (by simp)
  have hπ : IsIso (((frameSystem R (Fin n)).chainComplex k).homologyπ n) :=
    HomologicalComplex.isIso_homologyπ _ (n + 1) n (by simp)
      ((Rep.isZero_ofMulAction_of_isEmpty.of_iso
        ((frameSystem R (Fin n)).chainComplexXIso k _)).eq_of_src _ _)
  let D := generalPositionSystem R (Fin n)
  have hD := (HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp)).1
    (generalPositionSystem_chainComplex_exactAt (R := R) (m := Fin n) k (n + 1))
  let S := ShortComplex.mk (D.d k (n + 1)) (topFrameBoundary k R n)
    (d_comp_topFrameBoundary k R n)
  let φ : S ⟶ (D.chainComplex k).sc' (n + 2) (n + 1) n :=
    { τ₁ := (D.chainComplexXIso k _).inv
      τ₂ := (D.chainComplexXIso k _).inv
      τ₃ := inv (((frameSystem R (Fin n)).chainComplex k).homologyπ n) ≫
        HomologicalComplex.cyclesMap (ColumnSystem.chainComplexInclusion k
          (frameSystem_carrier_subset (R := R) (m := Fin n))) n ≫ (D.chainComplex k).iCycles n
      comm₁₂ := by simp [S]
      comm₂₃ := by simp [S, topFrameBoundary, D, -HomologicalComplex.cyclesMap_i] }
  have : IsIso φ.τ₁ := inferInstanceAs (IsIso (D.chainComplexXIso k _).inv)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (D.chainComplexXIso k _).inv)
  have : Mono φ.τ₃ := by
    dsimp only [φ]
    infer_instance
  exact (Rep.exact_iff_function_exact S).1
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hD)

variable (R n) in
/-- The coinvariants of the top homology of the complex of frames are generated by the classes
`⟨a₁, …, aₙ⟩`. -/
theorem span_range_topFrameClass :
    Submodule.span k (Set.range (topFrameClass k : (Fin n → Rˣ) → topFrameCoinvariants k R n)) =
      ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  obtain ⟨z, rfl⟩ := topFrameBoundary_surjective k R n y
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, Submodule.zero_mem]
  | add z w hz hw =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hz trivial) (hw trivial)
  | single A r =>
    rw [mk_topFrameBoundary_hom_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable {k} {M : Type*} [AddCommGroup M] [Module k M]

/-- Linear maps out of the coinvariants of the top homology agreeing on every `⟨a₁, …, aₙ⟩` are
equal. -/
@[ext]
theorem topFrameCoinvariants_hom_ext {f g : topFrameCoinvariants k R n →ₗ[k] M}
    (h : ∀ a, f (topFrameClass k a) = g (topFrameClass k a)) : f = g :=
  LinearMap.ext_on_range (span_range_topFrameClass k R n) h

/-- Additive maps out of the coinvariants of the top integral homology agreeing on every
`⟨a₁, …, aₙ⟩` are equal. -/
theorem topFrameCoinvariants_addHom_ext {f g : topFrameCoinvariants ℤ R n →+ M}
    (h : ∀ a, f (topFrameClass ℤ a) = g (topFrameClass ℤ a)) : f = g := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  obtain ⟨z, rfl⟩ := topFrameBoundary_surjective ℤ R n y
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add z w hz hw => simp only [map_add, hz, hw]
  | single A r =>
    -- the `ℤ`-module structure of the coinvariants is that of the underlying additive group
    have e := int_smul_eq_zsmul (Representation.Coinvariants.instModule
      (topFrameHomology ℤ R n).ρ) r (topFrameClass ℤ (generalPositionCoord A))
    rw [mk_topFrameBoundary_hom_single]
    refine (congrArg f e).trans (.trans ?_ (congrArg g e).symm)
    rw [map_zsmul, map_zsmul, h]

/-- **The presentation of the coinvariants of the top homology**: a function `f` of `n` units
which satisfies the exchange relation `TauCeti.topFrameClass_mul_sub_topFrameClass` extends to a
linear map sending `⟨a₁, …, aₙ⟩` to `f a`. -/
def topFrameCoinvariantsLift [Nontrivial R] (f : (Fin n → Rˣ) → M)
    (hf : ∀ (a l : Fin n → Rˣ) (u : Fin n → Fin n → Rˣ),
      (∀ i k, k ≠ i → (u i k : R) = l k - l i) →
        f (l * a) - f a = ∑ i : Fin n, (-1 : ℤ) ^ (n + 1 + i : ℕ) •
          f (i.castSucc.removeNth (Fin.snoc (a * u i) (l i) : Fin (n + 1) → Rˣ))) :
    topFrameCoinvariants k R n →ₗ[k] M :=
  (Submodule.liftQ _ (generalPositionLift f)
    (LinearMap.range_le_ker_iff.2 (generalPositionLift_comp_d hf))) ∘ₗ
  ((Representation.IntertwiningMap.exact_coinvariantsMap (exact_d_topFrameBoundary k R n)
    (topFrameBoundary_surjective k R n)).linearEquivOfSurjective
      (Representation.IntertwiningMap.coinvariantsMap_surjective
        (topFrameBoundary_surjective k R n))).symm.toLinearMap

/-- `TauCeti.topFrameCoinvariantsLift f hf` sends `⟨a₁, …, aₙ⟩` to `f a`. -/
@[simp]
theorem topFrameCoinvariantsLift_topFrameClass [Nontrivial R] (f : (Fin n → Rˣ) → M)
    (hf) (a : Fin n → Rˣ) : topFrameCoinvariantsLift (k := k) f hf (topFrameClass k a) = f a := by
  -- by definition of `topFrameClass`, and of `Coinvariants.map` on the class of a vector
  have h : topFrameClass k a = Representation.Coinvariants.map _ _ (topFrameBoundary k R n).hom
    (Representation.Coinvariants.mk _ (MonoidAlgebra.single (standardGeneralPosition a) 1)) := rfl
  rw [topFrameCoinvariantsLift, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h,
    Function.Exact.linearEquivOfSurjective_symm_apply]
  exact (generalPositionLift_mk_single f _).trans
    (congrArg f (generalPositionCoord_standardGeneralPosition a))

/-- For even `n` the classes `⟨a₁, …, aₙ⟩` do not vanish: some linear form takes the value `1` on
all of them. -/
theorem topFrameClass_ne_zero [Nontrivial k] [Nontrivial R] (hn : Even n) (a : Fin n → Rˣ) :
    topFrameClass k a ≠ 0 := by
  intro h
  have h1 := topFrameCoinvariantsLift_topFrameClass (k := k) (R := R) (fun _ ↦ (1 : k))
    (fun _ _ _ _ ↦ by
      simp only [sub_self, pow_add _ (n + 1), mul_smul, ← Finset.smul_sum, ← Finset.sum_smul]
      rw [Fin.sum_neg_one_pow, ite_eq_left hn, zero_smul, smul_zero]) a
  rw [h, map_zero] at h1
  exact zero_ne_one h1

variable (k R) [Nontrivial R]

/-- For `n = 0` the coinvariants are the coefficient ring, with basis the class `⟨⟩` of the empty
frame. -/
def topFrameCoinvariantsZeroEquiv : topFrameCoinvariants k R 0 ≃ₗ[k] k :=
  .ofLinearMap (topFrameCoinvariantsLift (fun _ ↦ 1) fun _ _ _ _ ↦ by simp)
    (LinearMap.toSpanSingleton k _ (topFrameClass k ![]))
    (by ext; simp) (by
      refine topFrameCoinvariants_hom_ext fun a ↦ ?_
      simp [Subsingleton.elim a ![]])

@[simp]
theorem topFrameCoinvariantsZeroEquiv_topFrameClass (a : Fin 0 → Rˣ) :
    topFrameCoinvariantsZeroEquiv k R (topFrameClass k a) = 1 := by
  simp [topFrameCoinvariantsZeroEquiv]

@[simp]
theorem topFrameCoinvariantsZeroEquiv_symm_apply (r : k) :
    (topFrameCoinvariantsZeroEquiv k R).symm r = r • topFrameClass k ![] :=
  (rfl)

/-- For `n = 1` and integral coefficients the coinvariants are the units of `R`, written additively,
the class `⟨a⟩` corresponding to `a`. -/
def topFrameCoinvariantsOneEquiv : topFrameCoinvariants ℤ R 1 ≃+ Additive Rˣ :=
  AddMonoidHom.toAddEquiv
    (topFrameCoinvariantsLift (fun a ↦ Additive.ofMul (a 0)) fun a l u _ ↦ by
      simp [Fin.removeNth, Fin.snoc]).toAddMonoidHom
    (AddMonoidHom.mk' (fun a : Additive Rˣ ↦ topFrameClass ℤ ![a.toMul]) fun a b ↦
      topFrameClass_singleton_mul ℤ a.toMul b.toMul)
    (topFrameCoinvariants_addHom_ext fun a ↦ by
      have ha : ![a 0] = a := funext fun i ↦ by simp [Subsingleton.elim i 0]
      simp [ha])
    (by ext; simp)

@[simp]
theorem topFrameCoinvariantsOneEquiv_topFrameClass (a : Fin 1 → Rˣ) :
    topFrameCoinvariantsOneEquiv R (topFrameClass ℤ a) = Additive.ofMul (a 0) := by
  simp [topFrameCoinvariantsOneEquiv]

@[simp]
theorem topFrameCoinvariantsOneEquiv_symm_apply (a : Additive Rˣ) :
    (topFrameCoinvariantsOneEquiv R).symm a = topFrameClass ℤ ![a.toMul] :=
  (rfl)

end Presentation

end TauCeti
