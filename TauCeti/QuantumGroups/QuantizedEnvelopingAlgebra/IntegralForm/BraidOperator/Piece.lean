/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Kernel
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.ChevalleyInvolution
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.SimpleRootFactorization
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.BraidOperator.Basic
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Halves
import TauCeti.QuantumGroups.QuantumInteger.Laurent.SMulMem

/-!
# Braid operators on the halves of the integral form

Let `A = ℤ[v, v⁻¹]`, let `U_A^+` be the positive part of the integral form of the quantized
enveloping algebra of a Cartan datum, and let `Tᵢ` be Lusztig's braid operator, for `v` with every
`vⱼ = v^(dⱼ)` generic. The operator `Tᵢ` does not preserve `U_A^+`. This file shows that
`U_A^+ ∩ Tᵢ(U_A^+)` consists of the elements of `U_A^+` killed by the right skew derivative `Rᵢ`,
and `U_A^+ ∩ Tᵢ⁻¹(U_A^+)` of those killed by the left skew derivative `Lᵢ`. It also defines the
graded pieces of these two intersections. The operator `Tᵢ⁻¹` identifies the pieces of the first
with those of the second, up to the reflection `sᵢ` of the degree, and the anti-involution `reverse`
identifies them in the same degree.

For the negative part `U_A^-` it defines the graded pieces of `U_A^- ∩ Tᵢ(U_A^-)` and
`U_A^- ∩ Tᵢ⁻¹(U_A^-)`. The Chevalley involution identifies them with those for `U_A^+`, with the
opposite degree.

## Main definitions and results

* `integralFormPositive_inf_map_braidOperator`, `integralFormPositive_inf_map_braidOperator_symm`:
  the two intersections in terms of the skew derivatives.
* `integralFormPositiveBraidPiece`, `integralFormPositiveBraidSymmPiece`: the parts of degree `β` of
  `U_A^+ ∩ Tᵢ(U_A^+)` and `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`.
* `integralFormPositiveBraidPieceEquiv`: `Tᵢ⁻¹` from the first in degree `β` onto the second in
  degree `sᵢβ`.
* `decompose_mem_integralFormPositiveBraidPiece`,
  `decompose_mem_integralFormPositiveBraidSymmPiece`: the two intersections contain the homogeneous
  components of their elements.
* `integralFormPositiveBraidPieceReverse`: `reverse` from the first onto the second in degree `β`.
* `integralFormNegativeBraidPiece`, `integralFormNegativeBraidSymmPiece`: the parts of degree `β` of
  `U_A^- ∩ Tᵢ(U_A^-)` and `U_A^- ∩ Tᵢ⁻¹(U_A^-)`.
* `chevalleyInvolution_mem_integralFormNegativeBraidPiece_iff`,
  `chevalleyInvolution_mem_integralFormNegativeBraidSymmPiece_iff`: their description by the
  Chevalley involution.
* `integralFormNegativeBraidPieceEquiv`, `integralFormNegativeBraidPieceReverse`,
  `decompose_mem_integralFormNegativeBraidPiece`,
  `decompose_mem_integralFormNegativeBraidSymmPiece`: the analogues for `U_A^-`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 38 and 41.
-/

public section

noncomputable section

open DirectSum LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K
local notation "χ" => cartanBraiding D (laurentParameter K)
local notation "hχ" => cartanBraiding_symm D (laurentParameter K)
local notation "H" => Half (cartanBraiding D (laurentParameter K))
  (cartanBraiding_symm D (laurentParameter K))
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)

/-! ### The intersections and the skew derivatives -/

variable (hgen : ∀ i, IsGenericQuantumParameter (laurentParameter K ^ D.symmetrizer i))

/-- For `x` in the half algebra with image `x⁺` in `U_A^+`, `Tᵢ⁻¹(x⁺)` is in `U_A^+` exactly when
the right skew derivative `Rᵢ(x)` vanishes. -/
theorem braidOperator_symm_positiveHalf_mem_integralFormPositive_iff {i : ι} {x : H}
    (hx : positiveHalf D v x ∈ integralFormPositive D K) :
    (braidOperator hgen i).symm (positiveHalf D v x) ∈ integralFormPositive D K ↔
      halfRemoveRight χ hχ i x = 0 := by
  rw [← braidOperator_symm_positiveHalf_mem_range_positiveHalf_iff hgen,
    ← integralForm_inf_adjoin_e (hgen i).of_pow, Algebra.mem_inf,
    Subalgebra.mem_restrictScalars, range_positiveHalf, and_iff_right]
  exact braidOperator_symm_mem_integralForm hgen i (integralFormPositive_le_integralForm D K hx)

/-- For `x` in the half algebra with image `x⁺` in `U_A^+`, `Tᵢ(x⁺)` is in `U_A^+` exactly when the
left skew derivative `Lᵢ(x)` vanishes. -/
theorem braidOperator_positiveHalf_mem_integralFormPositive_iff {i : ι} {x : H}
    (hx : positiveHalf D v x ∈ integralFormPositive D K) :
    braidOperator hgen i (positiveHalf D v x) ∈ integralFormPositive D K ↔
      halfRemove χ hχ i x = 0 := by
  rw [← braidOperator_positiveHalf_mem_range_positiveHalf_iff hgen,
    ← integralForm_inf_adjoin_e (hgen i).of_pow, Algebra.mem_inf,
    Subalgebra.mem_restrictScalars, range_positiveHalf, and_iff_right]
  exact braidOperator_mem_integralForm hgen i (integralFormPositive_le_integralForm D K hx)

private theorem exists_positiveHalf_eq {x : U} (hx : x ∈ integralFormPositive D K) :
    ∃ y : H, positiveHalf D v y = x := by
  have h := integralFormPositive_le_adjoin_e D K hx
  rw [Subalgebra.mem_restrictScalars, ← range_positiveHalf] at h
  exact (AlgHom.mem_range _).1 h

/-- If `e⁻¹` maps an element of `U_A^+` into `U_A^+` exactly when it comes from the subalgebra `S`
of the half algebra, then `U_A^+ ∩ e(U_A^+)` is the part of `U_A^+` that comes from `S`. -/
private theorem integralFormPositive_inf_map_eq (e : U ≃ₐ[K] U) (S : Subalgebra K H)
    (h : ∀ y, positiveHalf D v y ∈ integralFormPositive D K →
      (e.symm (positiveHalf D v y) ∈ integralFormPositive D K ↔ y ∈ S)) :
    integralFormPositive D K ⊓
        (integralFormPositive D K).map (e.toAlgHom.restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositive D K ⊓ (S.map (positiveHalf D v)).restrictScalars ℤ[T;T⁻¹] := by
  ext x
  rw [Algebra.mem_inf, Algebra.mem_inf]
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, rfl⟩ := exists_positiveHalf_eq hx
    have hy : e.symm (positiveHalf D v y) = z := (AlgEquiv.symm_apply_eq _).2 hzx.symm
    exact ⟨y, (h y hx).1 (hy.symm ▸ hz), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, (h y hx).2 hy, e.apply_symm_apply _⟩

/-- **`U_A^+ ∩ Tᵢ(U_A^+)`** consists of the elements of `U_A^+` killed by the right skew derivative
`Rᵢ`. -/
theorem integralFormPositive_inf_map_braidOperator (i : ι) :
    integralFormPositive D K ⊓ (integralFormPositive D K).map
        ((braidOperator hgen i).toAlgHom.restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositive D K ⊓
        ((halfRemoveRightKer χ hχ i).map (positiveHalf D v)).restrictScalars ℤ[T;T⁻¹] :=
  integralFormPositive_inf_map_eq _ _ fun _ hy =>
    (braidOperator_symm_positiveHalf_mem_integralFormPositive_iff hgen hy).trans
      mem_halfRemoveRightKer.symm

/-- **`U_A^+ ∩ Tᵢ⁻¹(U_A^+)`** consists of the elements of `U_A^+` killed by the left skew derivative
`Lᵢ`. -/
theorem integralFormPositive_inf_map_braidOperator_symm (i : ι) :
    integralFormPositive D K ⊓ (integralFormPositive D K).map
        ((braidOperator hgen i).symm.toAlgHom.restrictScalars ℤ[T;T⁻¹]) =
      integralFormPositive D K ⊓
        ((halfRemoveKer χ hχ i).map (positiveHalf D v)).restrictScalars ℤ[T;T⁻¹] :=
  integralFormPositive_inf_map_eq _ _ fun _ hy => by
    rw [AlgEquiv.symm_symm, mem_halfRemoveKer]
    exact braidOperator_positiveHalf_mem_integralFormPositive_iff hgen hy

/-! ### The graded pieces -/

/-- The part of degree `β` of `U_A^+ ∩ Tᵢ(U_A^+)`. -/
def integralFormPositiveBraidPiece (i : ι) (β : ι →₀ ℤ) : Submodule ℤ[T;T⁻¹] U :=
  integralFormPositivePiece D K β ⊓ (Subalgebra.toSubmodule (integralFormPositive D K)).comap
    ((braidOperator hgen i).symm.toLinearMap.restrictScalars ℤ[T;T⁻¹])

/-- The part of degree `β` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. -/
def integralFormPositiveBraidSymmPiece (i : ι) (β : ι →₀ ℤ) : Submodule ℤ[T;T⁻¹] U :=
  integralFormPositivePiece D K β ⊓ (Subalgebra.toSubmodule (integralFormPositive D K)).comap
    ((braidOperator hgen i).toLinearMap.restrictScalars ℤ[T;T⁻¹])

@[simp]
theorem mem_integralFormPositiveBraidPiece {i : ι} {β : ι →₀ ℤ} {x : U} :
    x ∈ integralFormPositiveBraidPiece hgen i β ↔ x ∈ integralFormPositivePiece D K β ∧
      (braidOperator hgen i).symm x ∈ integralFormPositive D K := Iff.rfl

@[simp]
theorem mem_integralFormPositiveBraidSymmPiece {i : ι} {β : ι →₀ ℤ} {x : U} :
    x ∈ integralFormPositiveBraidSymmPiece hgen i β ↔ x ∈ integralFormPositivePiece D K β ∧
      braidOperator hgen i x ∈ integralFormPositive D K := Iff.rfl

/-- For a subalgebra `P`, the operator `Tᵢ⁻¹` maps the part of degree `β` of `P ∩ Tᵢ(P)` onto the
part of degree `sᵢβ` of `P ∩ Tᵢ⁻¹(P)`. -/
private theorem map_braidOperator_symm_eq (P : Subalgebra ℤ[T;T⁻¹] U) {i : ι} {β : ι →₀ ℤ}
    {N N' : Submodule ℤ[T;T⁻¹] U}
    (hN : ∀ x, x ∈ N ↔ (x ∈ P ∧ x ∈ gradedPiece D v β) ∧ (braidOperator hgen i).symm x ∈ P)
    (hN' : ∀ x, x ∈ N' ↔ (x ∈ P ∧ x ∈ gradedPiece D v (D.rootLatticeReflection i β)) ∧
      braidOperator hgen i x ∈ P) :
    N.map ((braidOperator hgen i).symm.toLinearEquiv.restrictScalars ℤ[T;T⁻¹] :
      U →ₗ[ℤ[T;T⁻¹]] U) = N' := by
  refine Submodule.map_equiv_eq_iff.2 fun x => ?_
  rw [LinearEquiv.restrictScalars_apply, AlgEquiv.toLinearEquiv_apply, hN, hN',
    AlgEquiv.apply_symm_apply]
  refine ⟨fun h => ⟨⟨h.2, ?_⟩, h.1.1⟩,
    fun h => ⟨⟨h.2, braidOperator_symm_mem_gradedPiece hgen i h.1.2⟩, h.1.1⟩⟩
  have hd := braidOperator_mem_gradedPiece hgen i h.1.2
  rwa [AlgEquiv.apply_symm_apply, D.rootLatticeReflection_rootLatticeReflection] at hd

/-- `Tᵢ⁻¹` maps the part of degree `β` of `U_A^+ ∩ Tᵢ(U_A^+)` isomorphically onto the part of degree
`sᵢβ` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. -/
def integralFormPositiveBraidPieceEquiv (i : ι) (β : ι →₀ ℤ) :
    integralFormPositiveBraidPiece hgen i β ≃ₗ[ℤ[T;T⁻¹]]
      integralFormPositiveBraidSymmPiece hgen i (D.rootLatticeReflection i β) :=
  ((braidOperator hgen i).symm.toLinearEquiv.restrictScalars ℤ[T;T⁻¹]).ofSubmodules _ _
    (map_braidOperator_symm_eq hgen (integralFormPositive D K)
      (fun _ => by rw [mem_integralFormPositiveBraidPiece, mem_integralFormPositivePiece])
      fun _ => by rw [mem_integralFormPositiveBraidSymmPiece, mem_integralFormPositivePiece])

@[simp]
theorem coe_integralFormPositiveBraidPieceEquiv (i : ι) (β : ι →₀ ℤ)
    (x : integralFormPositiveBraidPiece hgen i β) :
    (integralFormPositiveBraidPieceEquiv hgen i β x : U) = (braidOperator hgen i).symm x := (rfl)

@[simp]
theorem coe_integralFormPositiveBraidPieceEquiv_symm (i : ι) (β : ι →₀ ℤ)
    (x : integralFormPositiveBraidSymmPiece hgen i (D.rootLatticeReflection i β)) :
    ((integralFormPositiveBraidPieceEquiv hgen i β).symm x : U) = braidOperator hgen i x := (rfl)

/-- The homogeneous components of an element of `U_A^+ ∩ Tᵢ(U_A^+)` are in the same intersection. -/
theorem decompose_mem_integralFormPositiveBraidPiece {i : ι} {x : U}
    (hx : x ∈ integralFormPositive D K)
    (hT : (braidOperator hgen i).symm x ∈ integralFormPositive D K) (β : ι →₀ ℤ) :
    (decompose (gradedPiece D v) x β : U) ∈ integralFormPositiveBraidPiece hgen i β := by
  refine (mem_integralFormPositiveBraidPiece hgen).2
    ⟨decompose_mem_integralFormPositivePiece D K hx β, ?_⟩
  have h := decompose_mem_integralFormPositivePiece D K hT (D.rootLatticeReflection i β)
  rw [coe_decompose_braidOperator_symm, D.rootLatticeReflection_rootLatticeReflection] at h
  exact (mem_integralFormPositivePiece.1 h).1

/-- The homogeneous components of an element of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)` are in the same
intersection. -/
theorem decompose_mem_integralFormPositiveBraidSymmPiece {i : ι} {x : U}
    (hx : x ∈ integralFormPositive D K)
    (hT : braidOperator hgen i x ∈ integralFormPositive D K) (β : ι →₀ ℤ) :
    (decompose (gradedPiece D v) x β : U) ∈ integralFormPositiveBraidSymmPiece hgen i β := by
  refine (mem_integralFormPositiveBraidSymmPiece hgen).2
    ⟨decompose_mem_integralFormPositivePiece D K hx β, ?_⟩
  have h := decompose_mem_integralFormPositivePiece D K hT (D.rootLatticeReflection i β)
  rw [coe_decompose_braidOperator, D.rootLatticeReflection_rootLatticeReflection] at h
  exact (mem_integralFormPositivePiece.1 h).1

/-- The anti-involution `reverse` maps the part of degree `β` of `U_A^+ ∩ Tᵢ(U_A^+)` isomorphically
onto that of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. -/
def integralFormPositiveBraidPieceReverse (i : ι) (β : ι →₀ ℤ) :
    integralFormPositiveBraidPiece hgen i β ≃ₗ[ℤ[T;T⁻¹]]
      integralFormPositiveBraidSymmPiece hgen i β :=
  LinearEquiv.ofLinearMap
    (((reverse D v).toLinearMap.restrictScalars ℤ[T;T⁻¹]).restrict fun x hx =>
      (mem_integralFormPositiveBraidSymmPiece hgen).2
        ⟨reverse_mem_integralFormPositivePiece hx.1, by
          have h := reverse_mem_integralFormPositive hx.2
          simpa [braidOperator_symm_apply] using h⟩)
    (((reverse D v).toLinearMap.restrictScalars ℤ[T;T⁻¹]).restrict fun x hx =>
      (mem_integralFormPositiveBraidPiece hgen).2
        ⟨reverse_mem_integralFormPositivePiece hx.1, by
          have h := reverse_mem_integralFormPositive hx.2
          simpa [braidOperator_symm_apply] using h⟩)
    (LinearMap.ext fun x => Subtype.ext (reverse_reverse D v x))
    (LinearMap.ext fun x => Subtype.ext (reverse_reverse D v x))

@[simp]
theorem coe_integralFormPositiveBraidPieceReverse (i : ι) (β : ι →₀ ℤ)
    (x : integralFormPositiveBraidPiece hgen i β) :
    (integralFormPositiveBraidPieceReverse hgen i β x : U) = reverse D v x := (rfl)

@[simp]
theorem coe_integralFormPositiveBraidPieceReverse_symm (i : ι) (β : ι →₀ ℤ)
    (x : integralFormPositiveBraidSymmPiece hgen i β) :
    ((integralFormPositiveBraidPieceReverse hgen i β).symm x : U) = reverse D v x := (rfl)

/-- The anti-involution `reverse` maps `x` into the part of degree `β` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`
exactly when `x` is in that of `U_A^+ ∩ Tᵢ(U_A^+)`. -/
theorem reverse_mem_integralFormPositiveBraidSymmPiece_iff {i : ι} {β : ι →₀ ℤ} {x : U} :
    reverse D v x ∈ integralFormPositiveBraidSymmPiece hgen i β ↔
      x ∈ integralFormPositiveBraidPiece hgen i β := by
  rw [mem_integralFormPositiveBraidPiece, mem_integralFormPositiveBraidSymmPiece,
    mem_integralFormPositivePiece, mem_integralFormPositivePiece, braidOperator_symm_apply,
    reverse_mem_integralFormPositive_iff, reverse_mem_integralFormPositive_iff,
    reverse_mem_gradedPiece_iff]

/-! ### The negative part -/

/-- The part of degree `β` of `U_A^- ∩ Tᵢ(U_A^-)`. -/
def integralFormNegativeBraidPiece (i : ι) (β : ι →₀ ℤ) : Submodule ℤ[T;T⁻¹] U :=
  integralFormNegativePiece D K β ⊓ (Subalgebra.toSubmodule (integralFormNegative D K)).comap
    ((braidOperator hgen i).symm.toLinearMap.restrictScalars ℤ[T;T⁻¹])

/-- The part of degree `β` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`. -/
def integralFormNegativeBraidSymmPiece (i : ι) (β : ι →₀ ℤ) : Submodule ℤ[T;T⁻¹] U :=
  integralFormNegativePiece D K β ⊓ (Subalgebra.toSubmodule (integralFormNegative D K)).comap
    ((braidOperator hgen i).toLinearMap.restrictScalars ℤ[T;T⁻¹])

@[simp]
theorem mem_integralFormNegativeBraidPiece {i : ι} {β : ι →₀ ℤ} {x : U} :
    x ∈ integralFormNegativeBraidPiece hgen i β ↔ x ∈ integralFormNegativePiece D K β ∧
      (braidOperator hgen i).symm x ∈ integralFormNegative D K := Iff.rfl

@[simp]
theorem mem_integralFormNegativeBraidSymmPiece {i : ι} {β : ι →₀ ℤ} {x : U} :
    x ∈ integralFormNegativeBraidSymmPiece hgen i β ↔ x ∈ integralFormNegativePiece D K β ∧
      braidOperator hgen i x ∈ integralFormNegative D K := Iff.rfl

/-- The Chevalley involution maps `x` into the part of degree `β` of `U_A^- ∩ Tᵢ(U_A^-)` exactly
when `x` is in the part of degree `-β` of `U_A^+ ∩ Tᵢ(U_A^+)`. -/
theorem chevalleyInvolution_mem_integralFormNegativeBraidPiece_iff {i : ι} {β : ι →₀ ℤ} {x : U} :
    chevalleyInvolution D v x ∈ integralFormNegativeBraidPiece hgen i β ↔
      x ∈ integralFormPositiveBraidPiece hgen i (-β) := by
  rw [mem_integralFormNegativeBraidPiece, mem_integralFormPositiveBraidPiece,
    chevalleyInvolution_mem_integralFormNegativePiece_iff]
  refine and_congr_right fun hx => ?_
  rw [braidOperator_symm_chevalleyInvolution hgen i (mem_integralFormPositivePiece.1 hx).2,
    neg_laurentParameter_pow_zpow_smul_mem_iff, chevalleyInvolution_mem_integralFormNegative_iff]

/-- The Chevalley involution maps `x` into the part of degree `β` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)` exactly
when `x` is in the part of degree `-β` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)`. -/
theorem chevalleyInvolution_mem_integralFormNegativeBraidSymmPiece_iff {i : ι} {β : ι →₀ ℤ}
    {x : U} :
    chevalleyInvolution D v x ∈ integralFormNegativeBraidSymmPiece hgen i β ↔
      x ∈ integralFormPositiveBraidSymmPiece hgen i (-β) := by
  rw [mem_integralFormNegativeBraidSymmPiece, mem_integralFormPositiveBraidSymmPiece,
    chevalleyInvolution_mem_integralFormNegativePiece_iff]
  refine and_congr_right fun hx => ?_
  rw [braidOperator_chevalleyInvolution hgen i (mem_integralFormPositivePiece.1 hx).2,
    neg_laurentParameter_pow_zpow_smul_mem_iff, chevalleyInvolution_mem_integralFormNegative_iff]

/-- The Chevalley involution maps `x` into the part of degree `β` of `U_A^+ ∩ Tᵢ(U_A^+)` exactly
when `x` is in the part of degree `-β` of `U_A^- ∩ Tᵢ(U_A^-)`. -/
theorem chevalleyInvolution_mem_integralFormPositiveBraidPiece_iff {i : ι} {β : ι →₀ ℤ} {x : U} :
    chevalleyInvolution D v x ∈ integralFormPositiveBraidPiece hgen i β ↔
      x ∈ integralFormNegativeBraidPiece hgen i (-β) := by
  rw [← neg_neg β, ← chevalleyInvolution_mem_integralFormNegativeBraidPiece_iff,
    chevalleyInvolution_chevalleyInvolution, neg_neg]

/-- The Chevalley involution maps `x` into the part of degree `β` of `U_A^+ ∩ Tᵢ⁻¹(U_A^+)` exactly
when `x` is in the part of degree `-β` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`. -/
theorem chevalleyInvolution_mem_integralFormPositiveBraidSymmPiece_iff {i : ι} {β : ι →₀ ℤ}
    {x : U} :
    chevalleyInvolution D v x ∈ integralFormPositiveBraidSymmPiece hgen i β ↔
      x ∈ integralFormNegativeBraidSymmPiece hgen i (-β) := by
  rw [← neg_neg β, ← chevalleyInvolution_mem_integralFormNegativeBraidSymmPiece_iff,
    chevalleyInvolution_chevalleyInvolution, neg_neg]

/-- The homogeneous components of an element of `U_A^- ∩ Tᵢ(U_A^-)` are in the same intersection. -/
theorem decompose_mem_integralFormNegativeBraidPiece {i : ι} {x : U}
    (hx : x ∈ integralFormNegative D K)
    (hT : (braidOperator hgen i).symm x ∈ integralFormNegative D K) (β : ι →₀ ℤ) :
    (decompose (gradedPiece D v) x β : U) ∈ integralFormNegativeBraidPiece hgen i β := by
  refine (mem_integralFormNegativeBraidPiece hgen).2
    ⟨decompose_mem_integralFormNegativePiece D K hx β, ?_⟩
  have h := decompose_mem_integralFormNegativePiece D K hT (D.rootLatticeReflection i β)
  rw [coe_decompose_braidOperator_symm, D.rootLatticeReflection_rootLatticeReflection] at h
  exact (mem_integralFormNegativePiece.1 h).1

/-- The homogeneous components of an element of `U_A^- ∩ Tᵢ⁻¹(U_A^-)` are in the same
intersection. -/
theorem decompose_mem_integralFormNegativeBraidSymmPiece {i : ι} {x : U}
    (hx : x ∈ integralFormNegative D K)
    (hT : braidOperator hgen i x ∈ integralFormNegative D K) (β : ι →₀ ℤ) :
    (decompose (gradedPiece D v) x β : U) ∈ integralFormNegativeBraidSymmPiece hgen i β := by
  refine (mem_integralFormNegativeBraidSymmPiece hgen).2
    ⟨decompose_mem_integralFormNegativePiece D K hx β, ?_⟩
  have h := decompose_mem_integralFormNegativePiece D K hT (D.rootLatticeReflection i β)
  rw [coe_decompose_braidOperator, D.rootLatticeReflection_rootLatticeReflection] at h
  exact (mem_integralFormNegativePiece.1 h).1

/-- `Tᵢ⁻¹` maps the part of degree `β` of `U_A^- ∩ Tᵢ(U_A^-)` isomorphically onto the part of degree
`sᵢβ` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`. -/
def integralFormNegativeBraidPieceEquiv (i : ι) (β : ι →₀ ℤ) :
    integralFormNegativeBraidPiece hgen i β ≃ₗ[ℤ[T;T⁻¹]]
      integralFormNegativeBraidSymmPiece hgen i (D.rootLatticeReflection i β) :=
  ((braidOperator hgen i).symm.toLinearEquiv.restrictScalars ℤ[T;T⁻¹]).ofSubmodules _ _
    (map_braidOperator_symm_eq hgen (integralFormNegative D K)
      (fun _ => by rw [mem_integralFormNegativeBraidPiece, mem_integralFormNegativePiece])
      fun _ => by rw [mem_integralFormNegativeBraidSymmPiece, mem_integralFormNegativePiece])

@[simp]
theorem coe_integralFormNegativeBraidPieceEquiv (i : ι) (β : ι →₀ ℤ)
    (x : integralFormNegativeBraidPiece hgen i β) :
    (integralFormNegativeBraidPieceEquiv hgen i β x : U) = (braidOperator hgen i).symm x := (rfl)

@[simp]
theorem coe_integralFormNegativeBraidPieceEquiv_symm (i : ι) (β : ι →₀ ℤ)
    (x : integralFormNegativeBraidSymmPiece hgen i (D.rootLatticeReflection i β)) :
    ((integralFormNegativeBraidPieceEquiv hgen i β).symm x : U) = braidOperator hgen i x := (rfl)

/-- The anti-involution `reverse` maps `x` into the part of degree `β` of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`
exactly when `x` is in that of `U_A^- ∩ Tᵢ(U_A^-)`. -/
theorem reverse_mem_integralFormNegativeBraidSymmPiece_iff {i : ι} {β : ι →₀ ℤ} {x : U} :
    reverse D v x ∈ integralFormNegativeBraidSymmPiece hgen i β ↔
      x ∈ integralFormNegativeBraidPiece hgen i β := by
  rw [mem_integralFormNegativeBraidPiece, mem_integralFormNegativeBraidSymmPiece,
    mem_integralFormNegativePiece, mem_integralFormNegativePiece, braidOperator_symm_apply,
    reverse_mem_integralFormNegative_iff, reverse_mem_integralFormNegative_iff,
    reverse_mem_gradedPiece_iff]

/-- The anti-involution `reverse` maps the part of degree `β` of `U_A^- ∩ Tᵢ(U_A^-)` isomorphically
onto that of `U_A^- ∩ Tᵢ⁻¹(U_A^-)`. -/
def integralFormNegativeBraidPieceReverse (i : ι) (β : ι →₀ ℤ) :
    integralFormNegativeBraidPiece hgen i β ≃ₗ[ℤ[T;T⁻¹]]
      integralFormNegativeBraidSymmPiece hgen i β :=
  ((reverse D v).restrictScalars ℤ[T;T⁻¹]).ofSubmodules _ _ <| Submodule.map_equiv_eq_iff.2
    fun _ => reverse_mem_integralFormNegativeBraidSymmPiece_iff hgen

@[simp]
theorem coe_integralFormNegativeBraidPieceReverse (i : ι) (β : ι →₀ ℤ)
    (x : integralFormNegativeBraidPiece hgen i β) :
    (integralFormNegativeBraidPieceReverse hgen i β x : U) = reverse D v x := (rfl)

@[simp]
theorem coe_integralFormNegativeBraidPieceReverse_symm (i : ι) (β : ι →₀ ℤ)
    (x : integralFormNegativeBraidSymmPiece hgen i β) :
    ((integralFormNegativeBraidPieceReverse hgen i β).symm x : U) = reverse D v x := by
  rw [integralFormNegativeBraidPieceReverse, LinearEquiv.ofSubmodules_symm_apply,
    LinearEquiv.restrictScalars_symm_apply, reverse_symm]

end TauCeti.QuantizedEnvelopingAlgebra
