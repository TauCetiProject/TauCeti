/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
public import TauCeti.Topology.LocallyConstant.CompactSupport
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.Topology.Algebra.Support.Extend
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix.LocallyConstant

/-!
# Lifting matched functions along a local homomorphism

Let `O` be a subring of a commutative ring `A` and `π : O → R` a map. A function `f` of matrices
over `R` lifts to a function of matrices over `A` (`Subring.matrixLift`): the lift is `f (π M)` at
a matrix `M` with entries in `O`, and `0` at a matrix with an entry outside `O`.

If `π` is a surjective ring homomorphism that reflects units, such as the reduction of a product of
complete local rings modulo an ideal contained in every maximal ideal, then the lifts of matched
functions (`Subring.AreMatrixPartners`) are matched, for the character `χ ∘ π`. The point is the
support condition: if the reduction of a matrix `M` over `O` consists of the first columns of an
invertible matrix, then so does `M`.

If `O` is open and `π` is locally constant, the lifts are locally constant. If `O` is compact, they
have compact support.

## Main definitions

* `Subring.matrixLift`: the lift of a function of matrices along a map `π : O → R`.
* `Subring.matrixLiftSchwartzBruhat`: over an open compact subring `O` and for a locally constant
  map `π`, the lift as a compactly supported locally constant function of the matrix entries.

## Main results

* `Subring.AreMatrixPartners.matrixLift`: lifts of matched functions are matched.
* `Subring.isLocallyConstant_matrixLift`: over an open subring `O`, lifts along a locally constant
  map are locally constant.
* `Subring.hasCompactSupport_matrixLift`: over a compact subring `O`, lifts have compact support.

## References

Adapted from `New.liftIntegralFn` in `src/Lib/General/LinearAlgebra/IntegralLattices.lean` and
`New.AreMatched.lift_of_reduction` in `src/Lib/General/LinearAlgebra/PartnerAlgebra.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the functions are complex valued and
matched over the whole ring `R`; here the values lie in any commutative monoid with zero, and the
functions are matched over any subring of `R`.
-/

public section

open Matrix

namespace Subring

variable {A R C m n : Type*} [CommRing A] (O : Subring A)

section Lift

variable [Zero C] (π : O → R) (f : Matrix m n R → C)

/-- The lift of a function `f` of matrices over `R` along `π : O → R`, for a subring `O` of `A`:
the function of matrices over `A` that is `f (π M)` at a matrix `M` with entries in `O`, and `0` at
a matrix with an entry outside `O`. -/
noncomputable def matrixLift : Matrix m n A → C :=
  Function.extend (fun M : Matrix m n O ↦ M.map Subtype.val) (fun M ↦ f (M.map π)) 0

/-- The lift is the extension by zero of `M ↦ f (π M)` from the matrices over `O`. -/
theorem matrixLift_def : O.matrixLift π f =
    Function.extend (fun M : Matrix m n O ↦ M.map Subtype.val) (fun M ↦ f (M.map π)) 0 :=
  (rfl)

/-- At a matrix with entries in `O`, the lift is `f` of the image under `π`. -/
@[simp]
theorem matrixLift_map (M : Matrix m n O) : O.matrixLift π f (M.map Subtype.val) = f (M.map π) :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ M

/-- At a matrix `x` with entries in `O`, the lift is `f` of the image of `x` under `π`. -/
theorem matrixLift_of_forall_mem {x : Matrix m n A} (hx : ∀ i j, x i j ∈ O) :
    O.matrixLift π f x = f (of fun i j ↦ π ⟨x i j, hx i j⟩) :=
  O.matrixLift_map π f (of fun i j ↦ ⟨x i j, hx i j⟩)

/-- At a matrix with an entry outside `O`, the lift vanishes. -/
theorem matrixLift_of_not_forall_mem {x : Matrix m n A} (hx : ¬∀ i j, x i j ∈ O) :
    O.matrixLift π f x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨M, hM⟩ ↦ hx fun i j ↦ hM ▸ (M i j).property

variable {O π f} in
/-- A matrix where the lift does not vanish comes from a matrix `M` over `O` with
`f (π M) ≠ 0`. -/
theorem exists_map_eq_of_matrixLift_ne_zero {x : Matrix m n A} (hx : O.matrixLift π f x ≠ 0) :
    ∃ M : Matrix m n O, M.map Subtype.val = x ∧ f (M.map π) ≠ 0 := by
  by_cases h : ∃ M : Matrix m n O, M.map Subtype.val = x
  · obtain ⟨M, rfl⟩ := h
    exact ⟨M, rfl, by rwa [matrixLift_map] at hx⟩
  · exact absurd (Function.extend_apply' _ _ _ h) hx

end Lift

section Partners

variable [CommRing R] [CommMonoidWithZero C] {a b : Type*} [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b] {O} {O' : Subring R} {χ : MulChar O' C}
  {Φ : Matrix a (b ⊕ a) R → C} {Ψ : Matrix (b ⊕ a) b R → C}

/-- **Lifts of matched functions are matched.** Let `π : O → O'` be a surjective ring homomorphism
that reflects units, between subrings of `A` and of `R`. If `Φ` and `Ψ` are matched over `O'` for
the character `χ`, then their lifts along `π` are matched over `O` for `χ ∘ π`. -/
theorem AreMatrixPartners.matrixLift (h : O'.AreMatrixPartners χ Φ Ψ) (π : O →+* O')
    [IsLocalHom π] (hπ : Function.Surjective π) :
    O.AreMatrixPartners (χ.compLocalHom π) (O.matrixLift (Subtype.val ∘ π) Φ)
      (O.matrixLift (Subtype.val ∘ π) Ψ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨M, rfl, hM⟩ := exists_map_eq_of_matrixLift_ne_zero hx
    rw [← Matrix.map_map] at hM
    obtain ⟨k, hk⟩ := h.row_support _ hM
    obtain ⟨g, hg, -⟩ := GeneralLinearGroup.exists_toRows₂_eq_and_map_eq π hπ
      (Matrix.map_injective O'.subtype_injective hk)
    exact ⟨g⁻¹, by rw [inv_inv, hg]⟩
  · obtain ⟨M, rfl, hM⟩ := exists_map_eq_of_matrixLift_ne_zero hy
    rw [← Matrix.map_map] at hM
    obtain ⟨k, hk⟩ := h.col_support _ hM
    obtain ⟨g, hg, -⟩ := GeneralLinearGroup.exists_toCols₁_eq_and_map_eq π hπ
      (Matrix.map_injective O'.subtype_injective hk)
    exact ⟨g, by rw [hg]⟩
  · have hk := h.apply_toRows₂_inv_eq (GeneralLinearGroup.map π k)
    rw [matrixLift_map, matrixLift_map, ← Matrix.map_map, ← Matrix.map_map,
      MulChar.compLocalHom_apply, RingHom.map_det]
    rwa [← map_inv] at hk

/-- Let `π : O → R` be a surjective ring homomorphism that reflects units. If `Φ` and `Ψ` are
matched over all of `R` for the character `χ`, then their lifts along `π` are matched over `O` for
`χ ∘ π`. -/
theorem AreMatrixPartners.matrixLift_of_top {χ : MulChar R C}
    (h : (⊤ : Subring R).AreMatrixPartners (χ.domRestrict ⊤) Φ Ψ) (π : O →+* R)
    [IsLocalHom π] (hπ : Function.Surjective π) :
    O.AreMatrixPartners (χ.compLocalHom π) (O.matrixLift π Φ) (O.matrixLift π Ψ) := by
  let e : R ≃+* (⊤ : Subring R) := Subring.topEquiv.symm
  have : IsLocalHom e.toRingHom := ⟨fun x hx ↦ by simpa using hx.map e.symm⟩
  have : IsLocalHom (e.toRingHom.comp π) := RingHom.isLocalHom_comp _ _
  have hχ : (χ.domRestrict (⊤ : Subring R)).compLocalHom (e.toRingHom.comp π) =
      χ.compLocalHom π := by
    ext u
    simp [e, MulChar.domRestrict_apply]
  have h' := h.matrixLift (e.toRingHom.comp π) (e.surjective.comp hπ)
  rwa [hχ] at h'

end Partners

section Topology

variable [TopologicalSpace A] {O} {π : O → R}

/-- Over a compact subring `O`, every lift has compact support. -/
theorem hasCompactSupport_matrixLift [R1Space A] [Zero C] (hO : IsCompact (O : Set A))
    (f : Matrix m n R → C) : HasCompactSupport (O.matrixLift π f) := by
  have : CompactSpace O := isCompact_iff_compactSpace.mp hO
  rw [matrixLift_def]
  exact (continuous_id.matrix_map
    continuous_subtypeVal).hasCompactSupport_extend_zero_of_compactSpace _

variable [Finite m] [Finite n]

/-- Over an open subring `O`, every lift along a locally constant map `π : O → R` is locally
constant. -/
theorem isLocallyConstant_matrixLift [ContinuousAdd A] [Zero C] (hO : IsOpen (O : Set A))
    (hπ : IsLocallyConstant π) (f : Matrix m n R → C) :
    IsLocallyConstant (O.matrixLift π f) := by
  -- For the discrete topology on `R`, the map `M ↦ π M` is continuous to a discrete space.
  have hf : IsLocallyConstant fun M : Matrix m n O ↦ f (M.map π) := by
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    exact ((IsLocallyConstant.iff_continuous fun M : Matrix m n O ↦ M.map π).2
      (continuous_id.matrix_map hπ.continuous)).comp f
  rw [matrixLift_def]
  exact hO.isOpenEmbedding_subtypeVal.isLocallyConstant_extend_matrix_map
    (O.toAddSubgroup.isClosed_of_isOpen hO).isClosedEmbedding_subtypeVal.isClosed_range hf

variable [ContinuousAdd A] [R1Space A] [Semiring C] (hO : IsOpen (O : Set A))
  (hOc : IsCompact (O : Set A)) (hπ : IsLocallyConstant π) (f : Matrix m n R → C)

/-- Over an open compact subring `O`, the lift of `f` along a locally constant map `π : O → R`, as a
locally constant function with compact support of the entries `(i, j) ↦ x i j` of a matrix `x`. -/
noncomputable def matrixLiftSchwartzBruhat : LocallyConstant.compactlySupported C (m × n → A) C :=
  LocallyConstant.compactlySupported.congrLeftₗ C C
    (Homeomorph.piCurry.symm : Matrix m n A ≃ₜ (m × n → A))
    ⟨⟨O.matrixLift π f, isLocallyConstant_matrixLift hO hπ f⟩,
      LocallyConstant.mem_compactlySupported.2 (hasCompactSupport_matrixLift hOc f)⟩

/-- The lift, read on the entries of a matrix. -/
@[simp]
theorem matrixLiftSchwartzBruhat_apply (x : m × n → A) :
    (matrixLiftSchwartzBruhat hO hOc hπ f : LocallyConstant (m × n → A) C) x =
      O.matrixLift π f (Matrix.of fun i j ↦ x (i, j)) := by
  rw [matrixLiftSchwartzBruhat, LocallyConstant.compactlySupported.congrLeftₗ_apply]
  -- `Homeomorph.piCurry` curries `x`
  rfl

end Topology

end Subring
