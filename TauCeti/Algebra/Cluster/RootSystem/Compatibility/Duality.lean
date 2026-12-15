/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.Flip
public import TauCeti.Algebra.Cluster.RootSystem.Bipartite.RootLength
public import TauCeti.Algebra.Cluster.RootSystem.Compatibility.Basic
public import TauCeti.LinearAlgebra.RootSystem.Component.InvariantForm
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Bipartite.FundamentalWeight

/-!
# Root-length duality, symmetry, and coroot-flip duality for compatibility

Given a base `b` of a finite crystallographic reduced root system over a field of characteristic
zero, the compatibility degree `(α || β)` satisfies:
* exact root-length duality `‖α‖² · (α || β) = ‖β‖² · (β || α)` for the invariant root form
  `P.RootForm` (and its integral counterpart `P.RootFormIn ℤ`);
* symmetry of vanishing `(α || β) = 0 ↔ (β || α) = 0`;
* coroot-flip duality `(α^∨ || β^∨) = (β || α)` under passing from `b` to `b.flip`.

## Main results

* `RootPairing.Base.rootForm_mul_compatibilityDegree_eq` and
  `RootPairing.Base.rootFormIn_mul_compatibilityDegree_eq`: exact root-length duality.
* `RootPairing.Base.compatibilityDegree_eq_zero_comm`: symmetry of vanishing of compatibility.
* `RootPairing.Base.compatibilityDegree_comm_of_rootForm_eq`: symmetry of compatibility degrees
  for roots of equal norm.
* `RootPairing.Base.compatibilityDegree_flip`: reversal of compatibility degree under the coroot
  flip.
* `RootPairing.Base.compatibilityDegree_almostPosNegativeSimple_of_coe_eq_reflectionPerm` and
  `RootPairing.Base.compatibilityDegree_almostPosNegativeSimple_right_of_coe_eq_reflectionPerm`:
  the two degrees between `-α_j` and the reflection `s_j(α_i)` of a simple root, given by the
  Cartan entry and its transpose.

## Convention note

In `Mathlib` and `TauCeti`, `b.cartanMatrix i j = P.pairingIn ℤ i j = ⟨α_i, α_j^∨⟩`, whereas
Fomin–Zelevinsky *Cluster algebras II* defines `a_{ij} = ⟨α_j, α_i^∨⟩ = b.cartanMatrixᵀ i j` so
that `s_i(α_j) = α_j - a_{ij} α_i` by `RootPairing.reflection_apply_root' ℤ` and
`RootPairing.Base.cartanMatrixIn_def`.

## References

* S. Fomin and A. Zelevinsky, *Y-systems and generalized associahedra*,
  Annals of Mathematics 158 (2003), §3 (Proposition 3.3).
* S. Fomin and A. Zelevinsky, *Cluster algebras II: Finite type classification*,
  Inventiones Mathematicae 154 (2003), §3.
-/

public noncomputable section

namespace RootPairing.Base

open TauCeti
open Bool (altBool)

/-! ### Root-length duality and symmetry of compatibility -/

section Duality

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

private lemma rootForm_mul_compatibilityDegree_of_one_ne [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool) {i j : b.support} (hne : c i ≠ c j) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j 1) : K) =
      P.RootForm (P.root (almostPosChain b c j 1 : ι))
          (P.root (almostPosChain b c j 1 : ι)) *
        (b.compatibilityDegree (almostPosChain b c j 1) (b.almostPosNegativeSimple i) : K) := by
  have hij : i ≠ j := fun heq ↦ hne (congrArg c heq)
  have hL : b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j 1) = 0 := by
    rw [almostPosChain_one, compatibilityDegree_almostPosNegativeSimple_almostPosSimple,
      ite_eq_right hij]
  have hR : b.compatibilityDegree (almostPosChain b c j 1) (b.almostPosNegativeSimple i) = 0 := by
    rw [almostPosChain_one,
      ← b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_eq c rfl,
      ← b.bipartiteAlmostPosReflection_almostPosNegativeSimple_of_ne c hne,
      compatibilityDegree_bipartiteAlmostPosReflection,
      compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple]
  rw [hL, hR, Nat.cast_zero, mul_zero, mul_zero]

private lemma rootForm_mul_compatibilityDegree_of_chain [Fintype ι] [DecidableEq ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i j : b.support) {m : ℕ}
    (hm1 : 1 ≤ m) (hmh : m ≤ orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c))
    (h1ne : ¬ (m = 1 ∧ c i ≠ c j)) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) (almostPosChain b c j m) : K) =
      P.RootForm (P.root (almostPosChain b c j m : ι))
          (P.root (almostPosChain b c j m : ι)) *
        (b.compatibilityDegree (almostPosChain b c j m) (b.almostPosNegativeSimple i) : K) := by
  obtain ⟨hm'1, hm'm, hRF⟩ :=
    b.rootForm_weylWalk_smul_root_fundamentalCoweightBasis_flip c i j hm1 h1ne
  let m' := if c i = altBool (c j) (m - 1) then m else m - 1
  have hpos1 := b.isPos_almostPosChain_and_coe_eq c hconn j hm1 hmh
  have hpos2 := b.isPos_almostPosChain_and_coe_eq c hconn i hm'1 (hm'm.trans hmh)
  have hcoe1 : b.rootCoefficients (almostPosChain b c j m : ι) i =
      ((b.compatibilityDegree (b.almostPosNegativeSimple i)
        (almostPosChain b c j m) : ℕ) : ℤ) := by
    rw [compatibilityDegree_almostPosNegativeSimple,
      Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos1.1 i)]
  have hcoe2 : b.rootCoefficients (almostPosChain b c i m' : ι) j =
      ((b.compatibilityDegree (almostPosChain b c j m)
        (b.almostPosNegativeSimple i) : ℕ) : ℤ) := by
    have hmem := b.almostPosWalk_mem_closure c (c j) m
    -- The inverse walk sends the chain term back to `-α_j` and `-α_i` to the chain term `m'`.
    have hback : (b.almostPosWalk c (c j) m)⁻¹ (almostPosChain b c j m) =
        b.almostPosNegativeSimple j := by
      rw [almostPosChain_def, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [← compatibilityDegree_eq_of_mem_closure b c (Subgroup.inv_mem _ hmem)
      (almostPosChain b c j m) (b.almostPosNegativeSimple i), hback,
      b.almostPosWalk_inv_almostPosNegativeSimple c i j hm1,
      compatibilityDegree_almostPosNegativeSimple,
      Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos2.1 j)]
  have h2 := congrArg (fun x : K ↦ 2 * x) hRF
  rw [P.weylGroup_apply_root, P.weylGroup_apply_root, ← hpos1.2, ← hpos2.2,
    b.two_mul_rootForm_fundamentalCoweightBasis_flip,
    b.two_mul_rootForm_fundamentalCoweightBasis_flip,
    hcoe1, hcoe2, Int.cast_natCast, Int.cast_natCast] at h2
  have hnorm_j : P.RootForm (P.root (almostPosChain b c j m : ι))
      (P.root (almostPosChain b c j m : ι)) =
      P.RootForm (P.root (j : ι)) (P.root (j : ι)) := by
    rw [almostPosChain_def,
      b.rootForm_self_apply_of_mem_closure_bipartiteAlmostPosReflection c
        (b.almostPosWalk_mem_closure c (c j) m),
      rootForm_self_almostPosNegativeSimple]
  rw [rootForm_self_almostPosNegativeSimple, hnorm_j]
  exact h2

private lemma rootForm_mul_compatibilityDegree_of_connected [Fintype ι]
    (c : (coxeterMatrixOfBase P b).graph.Coloring Bool)
    (hconn : (diagramGraph b.cartanMatrix).Connected) (i : b.support) (β : b.almostPosRoots) :
    P.RootForm (P.root (b.almostPosNegativeSimple i : ι))
        (P.root (b.almostPosNegativeSimple i : ι)) *
        (b.compatibilityDegree (b.almostPosNegativeSimple i) β : K) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι)) *
        (b.compatibilityDegree β (b.almostPosNegativeSimple i) : K) := by
  classical
  obtain hpos | ⟨k, rfl⟩ := b.isPos_or_exists_eq_almostPosNegativeSimple β
  · obtain ⟨j, m, hm, rfl⟩ := b.exists_almostPosChain_eq c hconn β
    let h := orderOf ((weylCoxeterSystem P b).bipartiteCoxeterElement c)
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by
      rw [hm0, almostPosChain_zero] at hpos; exact b.not_isPos_almostPosNegativeSimple j hpos
    have hmh : m ≤ h := Nat.le_of_not_lt fun hlt ↦ by
      have hm_end : m = h + 1 := by omega
      rw [hm_end, almostPosChain_orderOf_add_one b c hconn] at hpos
      exact b.not_isPos_almostPosNegativeSimple (oppositionPerm P b j) hpos
    by_cases h1ne : m = 1 ∧ c i ≠ c j
    · obtain ⟨rfl, hne⟩ := h1ne
      exact rootForm_mul_compatibilityDegree_of_one_ne b c hne
    · exact rootForm_mul_compatibilityDegree_of_chain b c hconn i j hm1 hmh h1ne
  · simp only [compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple,
      Nat.cast_zero, mul_zero]

/-- **Exact root-length duality** for the compatibility degree:
`‖α‖² · (α || β) = ‖β‖² · (β || α)` in `K`, for the canonical Weyl-invariant root form
`P.RootForm`. -/
theorem rootForm_mul_compatibilityDegree_eq [Fintype ι] (α β : b.almostPosRoots) :
    P.RootForm (P.root (α : ι)) (P.root (α : ι)) * (b.compatibilityDegree α β : K) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι)) * (b.compatibilityDegree β α : K) := by
  classical
  by_cases hcomp : P.componentOf (α : ι) = P.componentOf (β : ι)
  · let C := P.componentOf (α : ι)
    let : Nonempty C.supp := C.nonempty_supp.to_subtype
    let αC := b.almostPosComponentEquiv C ⟨α, rfl⟩
    let βC := b.almostPosComponentEquiv C ⟨β, hcomp.symm⟩
    let bC := b.componentBase C
    let cC := b.coloringComponent
      (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some C
    obtain ⟨i, g, hg, hαC⟩ :=
      bC.exists_mem_closure_bipartiteAlmostPosReflection_apply_almostPosNegativeSimple cC αC
    have hneg := bC.rootForm_mul_compatibilityDegree_of_connected cC
      (TauCeti.connected_diagramGraph_cartanMatrix (b.componentBase C)) i (g⁻¹ βC)
    have hnormα : (P.componentPairing C).RootForm ((P.componentPairing C).root αC.val)
        ((P.componentPairing C).root αC.val) =
        (P.componentPairing C).RootForm
          ((P.componentPairing C).root (bC.almostPosNegativeSimple i).val)
          ((P.componentPairing C).root (bC.almostPosNegativeSimple i).val) := by
      rw [← hαC, bC.rootForm_self_apply_of_mem_closure_bipartiteAlmostPosReflection cC hg]
    have hnormβ : (P.componentPairing C).RootForm
        ((P.componentPairing C).root (g⁻¹ βC).val) ((P.componentPairing C).root (g⁻¹ βC).val) =
        (P.componentPairing C).RootForm
          ((P.componentPairing C).root βC.val) ((P.componentPairing C).root βC.val) :=
      bC.rootForm_self_apply_of_mem_closure_bipartiteAlmostPosReflection cC
        (Subgroup.inv_mem _ hg) βC
    have hdeg1 : bC.compatibilityDegree (bC.almostPosNegativeSimple i) (g⁻¹ βC) =
        bC.compatibilityDegree αC βC := by
      rw [← hαC, ← bC.compatibilityDegree_eq_of_mem_closure cC hg]; simp
    have hdeg2 : bC.compatibilityDegree (g⁻¹ βC) (bC.almostPosNegativeSimple i) =
        bC.compatibilityDegree βC αC := by
      rw [← hαC, ← bC.compatibilityDegree_eq_of_mem_closure cC hg]; simp
    rw [← hnormα, hnormβ, hdeg1, hdeg2] at hneg
    have hα_eq : α = (b.almostPosComponentEquiv C).symm αC := by simp [αC]
    have hβ_eq : β = (b.almostPosComponentEquiv C).symm βC := by simp [βC]
    rw [b.compatibilityDegree_componentBase C αC βC,
      b.compatibilityDegree_componentBase C βC αC, ← hα_eq, ← hβ_eq] at hneg
    have hrf (γ : C.supp) : (P.componentPairing C).RootForm ((P.componentPairing C).root γ)
        ((P.componentPairing C).root γ) = P.RootForm (P.root (γ : ι)) (P.root (γ : ι)) := by
      simp only [P.rootForm_componentPairing C, LinearMap.BilinForm.restrict_apply,
        LinearMap.domRestrict_apply, P.coe_componentPairing_root]
    simpa only [hrf αC.val, hrf βC.val, αC, βC, coe_almostPosComponentEquiv] using hneg
  · rw [b.compatibilityDegree_eq_zero_of_componentOf_ne hcomp,
      b.compatibilityDegree_eq_zero_of_componentOf_ne (Ne.symm hcomp),
      Nat.cast_zero, mul_zero, mul_zero]

/-- Integral form of root-length duality:
`RootFormIn ℤ α α * (α || β) = RootFormIn ℤ β β * (β || α)`. -/
theorem rootFormIn_mul_compatibilityDegree_eq [Fintype ι] (α β : b.almostPosRoots) :
    P.RootFormIn ℤ (P.rootSpanMem ℤ (α : ι)) (P.rootSpanMem ℤ (α : ι)) *
        (b.compatibilityDegree α β : ℤ) =
      P.RootFormIn ℤ (P.rootSpanMem ℤ (β : ι)) (P.rootSpanMem ℤ (β : ι)) *
        (b.compatibilityDegree β α : ℤ) := by
  have h0 : algebraMap ℤ K
      (P.RootFormIn ℤ (P.rootSpanMem ℤ (α : ι)) (P.rootSpanMem ℤ (α : ι)) *
        (b.compatibilityDegree α β : ℤ)) =
      algebraMap ℤ K
        (P.RootFormIn ℤ (P.rootSpanMem ℤ (β : ι)) (P.rootSpanMem ℤ (β : ι)) *
          (b.compatibilityDegree β α : ℤ)) := by
    simp only [map_mul, map_natCast, P.algebraMap_rootFormIn]
    exact b.rootForm_mul_compatibilityDegree_eq α β
  exact FaithfulSMul.algebraMap_injective ℤ K h0

/-- **Symmetry of compatibility** (Fomin–Zelevinsky, *Y-systems and generalized associahedra*,
Proposition 3.3(2)): `(α || β) = 0 ↔ (β || α) = 0`. -/
theorem compatibilityDegree_eq_zero_comm (α β : b.almostPosRoots) :
    b.compatibilityDegree α β = 0 ↔ b.compatibilityDegree β α = 0 := by
  let := Fintype.ofFinite ι
  have h := b.rootForm_mul_compatibilityDegree_eq α β
  have hα : P.RootForm (P.root (α : ι)) (P.root (α : ι)) ≠ 0 :=
    RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (α : ι)
  have hβ : P.RootForm (P.root (β : ι)) (P.root (β : ι)) ≠ 0 :=
    RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β : ι)
  constructor <;> intro h0
  · rw [h0, Nat.cast_zero, mul_zero, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left hβ
  · rw [h0, Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at h
    exact h.resolve_left hα

/-- When two almost-positive roots have equal root-form norm, their compatibility degrees are
equal. This applies, for instance, to two roots of the same simply-laced irreducible component;
roots in different irreducible components have both degrees zero
(`RootPairing.Base.compatibilityDegree_eq_zero_of_componentOf_ne`). -/
theorem compatibilityDegree_comm_of_rootForm_eq [Fintype ι] {α β : b.almostPosRoots}
    (h : P.RootForm (P.root (α : ι)) (P.root (α : ι)) =
      P.RootForm (P.root (β : ι)) (P.root (β : ι))) :
    b.compatibilityDegree α β = b.compatibilityDegree β α := by
  have heq := b.rootForm_mul_compatibilityDegree_eq α β
  rw [h] at heq
  exact Nat.cast_injective (mul_left_cancel₀
    (RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β : ι)) heq)

end Duality

/-! ### Coroot-flip duality -/

section Flip

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [Finite ι]
  [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem] (b : P.Base)

/-- The coroot-flipped degree satisfies the negative-simple axiom of `b.flip`: the degree of
`β` against `-α_i` is the `i`-th simple-coroot coefficient of `β^∨`. -/
private lemma compatibilityDegree_flip_negSimple (i : b.flip.support)
    (β' : b.flip.almostPosRoots) :
    b.compatibilityDegree (b.almostPosFlipEquiv.symm β')
        (b.almostPosFlipEquiv.symm (b.flip.almostPosNegativeSimple i)) =
      (b.flip.rootCoefficients (β' : ι) i).toNat := by
  classical
  let := Fintype.ofFinite ι
  set i₀ := b.flipSupportEquiv i
  set β₀ := b.almostPosFlipEquiv.symm β'
  have hi : b.flipSupportEquiv.symm i₀ = i := Equiv.symm_apply_apply _ _
  have hneg : b.almostPosFlipEquiv.symm (b.flip.almostPosNegativeSimple i) =
      b.almostPosNegativeSimple i₀ := by
    rw [Equiv.symm_apply_eq, almostPosFlipEquiv_almostPosNegativeSimple, hi]
  have hβ : (β₀ : ι) = (β' : ι) := b.coe_almostPosFlipEquiv_symm β'
  rw [hneg, ← hβ, ← hi]
  rcases b.isPos_or_exists_eq_almostPosNegativeSimple β₀ with hpos | ⟨k, hβ₀⟩
  · -- Root-length duality against `-α_i₀`, compared with the coroot coefficients of `β₀`.
    have h1 := b.rootForm_mul_compatibilityDegree_eq β₀ (b.almostPosNegativeSimple i₀)
    have hdeg : ((b.rootCoefficients (β₀ : ι) i₀).toNat : K) =
        (b.rootCoefficients (β₀ : ι) i₀ : K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (b.zero_le_rootCoefficients_iff.mpr hpos i₀)]
    rw [rootForm_self_almostPosNegativeSimple, b.compatibilityDegree_almostPosNegativeSimple, hdeg,
      ← b.rootForm_mul_rootCoefficients_flip (β₀ : ι) i₀] at h1
    have hcancel := mul_left_cancel₀
      (RootPairing.IsAnisotropic.rootForm_root_ne_zero (P := P) (β₀ : ι)) h1
    have hint : ((b.compatibilityDegree β₀ (b.almostPosNegativeSimple i₀) : ℕ) : ℤ) =
        b.flip.rootCoefficients (β₀ : ι) (b.flipSupportEquiv.symm i₀) :=
      Int.cast_injective (α := K) (by rw [Int.cast_natCast]; exact hcancel)
    rw [← hint, Int.toNat_natCast]
  · -- Both sides are degrees between negative simple roots, of `b` and of `b.flip`.
    rw [hβ₀, compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple,
      ← b.coe_almostPosFlipEquiv, almostPosFlipEquiv_almostPosNegativeSimple,
      ← b.flip.compatibilityDegree_almostPosNegativeSimple,
      b.flip.compatibilityDegree_almostPosNegativeSimple_almostPosNegativeSimple]

/-- **Coroot-flip duality** (Fomin–Zelevinsky, *Y-systems and generalized associahedra*,
Proposition 3.3): `(α^∨ || β^∨) = (β || α)` for all `α, β ∈ b.almostPosRoots`. -/
@[simp]
theorem compatibilityDegree_flip (α β : b.almostPosRoots) :
    b.flip.compatibilityDegree (b.almostPosFlipEquiv α) (b.almostPosFlipEquiv β) =
      b.compatibilityDegree β α := by
  classical
  let c := (RootPairing.nonempty_coloring_graph_coxeterMatrixOfBase P b).some
  -- The reversed degree transported to `b.flip` satisfies the two axioms characterising
  -- `b.flip.compatibilityDegree` for the transported colouring.
  let f : b.flip.almostPosRoots → b.flip.almostPosRoots → ℕ :=
    fun x y ↦ b.compatibilityDegree (b.almostPosFlipEquiv.symm y) (b.almostPosFlipEquiv.symm x)
  have hf_unique : f = b.flip.compatibilityDegree :=
    (b.flip.existsUnique_compatibilityDegree (b.coloringFlip c)).unique
      ⟨fun i β' ↦ b.compatibilityDegree_flip_negSimple i β',
      fun x u v ↦ by
        obtain ⟨u, rfl⟩ := b.almostPosFlipEquiv.surjective u
        obtain ⟨v, rfl⟩ := b.almostPosFlipEquiv.surjective v
        simp only [f, b.bipartiteAlmostPosReflection_almostPosFlipEquiv, Equiv.symm_apply_apply,
          b.compatibilityDegree_bipartiteAlmostPosReflection c x]⟩
      ⟨b.flip.compatibilityDegree_almostPosNegativeSimple,
        b.flip.compatibilityDegree_bipartiteAlmostPosReflection (b.coloringFlip c)⟩
  rw [← hf_unique]
  simp only [f, Equiv.symm_apply_apply]

/-- The compatibility degree of `-α_j` with an almost-positive root `β` whose index is the
reflection `s_j(α_i) = α_i - ⟨α_i, α_j^∨⟩ α_j` of a simple root is `max (-⟨α_i, α_j^∨⟩) 0`. -/
theorem compatibilityDegree_almostPosNegativeSimple_of_coe_eq_reflectionPerm {i j : b.support}
    {β : b.almostPosRoots} (hβ : (β : ι) = P.reflectionPerm j i) :
    b.compatibilityDegree (b.almostPosNegativeSimple j) β = (-b.cartanMatrix i j).toNat := by
  classical
  rw [compatibilityDegree_almostPosNegativeSimple, hβ, b.rootCoefficients_reflectionPerm_coe,
    Pi.sub_apply, Pi.single_eq_same]
  by_cases hij : i = j
  · rw [hij, Pi.single_eq_same, b.cartanMatrix_apply_same]
    rfl
  · rw [Pi.single_eq_of_ne (Ne.symm hij), zero_sub]

/-- The compatibility degree of an almost-positive root `β` whose index is the reflection
`s_j(α_i)` of a simple root with `-α_j` is `max (-⟨α_j, α_i^∨⟩) 0`, given by the transposed
Cartan entry: by coroot-flip duality it is the degree of `-α_j^∨` with
`s_j(α_i)^∨ = α_i^∨ - ⟨α_j, α_i^∨⟩ α_j^∨`. -/
theorem compatibilityDegree_almostPosNegativeSimple_right_of_coe_eq_reflectionPerm
    {i j : b.support} {β : b.almostPosRoots} (hβ : (β : ι) = P.reflectionPerm j i) :
    b.compatibilityDegree β (b.almostPosNegativeSimple j) = (-b.cartanMatrix j i).toNat := by
  have hβ' : (b.almostPosFlipEquiv β : ι) =
      P.flip.reflectionPerm (b.flipSupportEquiv.symm j) (b.flipSupportEquiv.symm i) := by
    rw [b.coe_almostPosFlipEquiv, hβ, P.flip_reflectionPerm, coe_flipSupportEquiv_symm_apply,
      coe_flipSupportEquiv_symm_apply]
  rw [← b.compatibilityDegree_flip, almostPosFlipEquiv_almostPosNegativeSimple,
    b.flip.compatibilityDegree_almostPosNegativeSimple_of_coe_eq_reflectionPerm hβ',
    b.cartanMatrix_flip, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Flip

end RootPairing.Base
