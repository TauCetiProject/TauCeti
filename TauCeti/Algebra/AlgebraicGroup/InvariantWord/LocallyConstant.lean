/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ClosedOrbit
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Locally constant lifts and locally constant invariants

Let `G = Spec H` be a linearly reductive affine group over an algebraically closed field `k`, let a
group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism from a topological group. This file
compares two topological conditions on a crossed cocycle `c` of `Γ` with values in `G(k)`:

* the lift `γ ↦ (c γ, q γ)` to `G(k) ⋊ Q` is locally constant, that is, its kernel is open;
* the values of the invariants of `c` at tuples of elements of `Γ` are locally constant functions of
  the tuple.

The second condition is a condition on the character of the invariant word algebra that `c` gives.
It follows from the first. The converse needs a condition on `c`, because a character does not
determine a crossed cocycle: a homomorphism from `Γ` to the additive group of `k` gives a unipotent
representation of dimension `2`. Its invariants are constant, but its kernel need not be open.

The condition here is that there is a tuple `δ` in `Γ` such that `c ∘ δ` has a closed orbit, and
such that each gauge transformation that fixes the values of `c` at `δ` fixes `c`. The theorem
`TauCeti.InvariantWordAlgebra.exists_hasClosedGaugeOrbit_and_forall_smul_eq` gives such a tuple if
each tuple is a part of a tuple with a closed orbit.

If translations of `Γ` are continuous, then for the converse it is sufficient to know the invariants
of the tuples `(δ, σ)` for `σ` near `1`, because finitely many of them detect the kernel of the
lift. There is no condition on `q`: the invariants also see the image of `σ` in `Q`.

## Main results

* `TauCeti.InvariantWordAlgebra.isOpen_ker_toSemidirectHom`: the kernel of the lift is open if the
  invariants of `(δ, σ)` are constant for `σ` near `1`.
* `TauCeti.InvariantWordAlgebra.isLocallyConstant_toSemidirectHom_iff`: the lift is locally constant
  if and only if the invariants are locally constant.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
* J. Quast, *Deformations of G-valued pseudocharacters*, Theorem 3.7.
-/

public section

open CategoryTheory Filter Topology

universe u v w

namespace TauCeti.InvariantWordAlgebra

open crossedCocycleFunctor

/-- The functor of points of the affine group `Spec H`, on commutative `k`-algebras. -/
local notation "𝐏[" k ", " H "]" => HopfAlgebra.pointsFunctor (R := k) (H := H)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [_root_.HopfAlgebra k H]
  [Algebra.FiniteType k H] {Q : Type v} [Group Q]
  {φ : ∀ R, Q →* MulAut (𝐏[k, H].obj R)}
  {hφ : ∀ ⦃R T : CommAlgCat.{u} k⦄ (f : R ⟶ T) (q : Q) (n : 𝐏[k, H].obj R),
    𝐏[k, H].map f (φ R q n) = φ T q (𝐏[k, H].map f n)}
  {Γ : Type w} [Group Γ] {q : Γ →* Q} (c : CrossedCocycle ((φ (.of k k)).comp q))
  [TopologicalSpace Γ] {n : ℕ} {δ : Fin n → Γ}
  (hδ : HasClosedGaugeOrbit _ φ hφ (𝟙 _) (θ := q.comp (FreeGroup.lift δ))
    (c.comap (FreeGroup.lift δ)))
  (hstab : ∀ g : 𝐏[k, H].obj (.of k k), (∀ i, (g • c) (δ i) = c (δ i)) → g • c = c)
  (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)

include hδ hstab hH

/-- **Invariants that are constant near `1` give an open kernel.** Let `Spec H` be linearly
reductive. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. If the value of each invariant at the
tuple `(δ, σ)` is constant for `σ` near `1`, then the kernel of the lift `γ ↦ (c γ, q γ)` is
open. -/
theorem isOpen_ker_toSemidirectHom [SeparatelyContinuousMul Γ]
    (h : ∀ f : invariants _ φ hφ (n + 1), ∀ᶠ σ in 𝓝 1,
      evalCocycle c (ι _ φ hφ q (Fin.snoc δ σ) f) = evalCocycle c (ι _ φ hφ q (Fin.snoc δ 1) f)) :
    IsOpen (c.toSemidirectHom.ker : Set Γ) := by
  obtain ⟨s, hs⟩ := exists_finset_forall_toSemidirectHom_eq_one c hH hδ hstab
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [(eventually_all_finset s).2 fun f _ ↦ h f] with σ hσ
  exact MonoidHom.mem_ker.2 (hs σ hσ)

/-- **The lift is locally constant if and only if the invariants are.** Let `Spec H` be linearly
reductive. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and such that each gauge
transformation that fixes the values of `c` at `δ` fixes `c`. The lift `γ ↦ (c γ, q γ)` is locally
constant if and only if the value of each invariant is a locally constant function of the tuple.

The multiplication of `Γ` need not be continuous. To compare the lift at `σ` and at `τ`, the proof
applies the detection of the kernel to `τ⁻¹ * σ`. The invariants of `(δ, τ⁻¹ * σ)` are invariants of
`(δ, τ, σ)`. -/
theorem isLocallyConstant_toSemidirectHom_iff :
    IsLocallyConstant c.toSemidirectHom ↔ ∀ (m : ℕ) (f : invariants _ φ hφ m),
      IsLocallyConstant fun γ : Fin m → Γ ↦ evalCocycle c (ι _ φ hφ q γ f) := by
  refine ⟨fun h m f ↦ ?_, fun h ↦ ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun γ ↦ ?_
    filter_upwards [eventually_all.2 fun i ↦
      (continuous_apply i).tendsto γ |>.eventually (h.eventually_eq (γ i))] with γ' hγ'
    exact (evalCocycle_ι c γ' f).trans <| (congrArg (f.val (.of k k)) (funext hγ')).trans
      (evalCocycle_ι c γ f).symm
  · obtain ⟨s, hs⟩ := exists_finset_forall_toSemidirectHom_eq_one c hH hδ hstab
    -- The words that give the tuple `(δ, τ⁻¹ * σ)` in the letters `(δ, τ, σ)`.
    let t : Fin (n + 1) → FreeGroup (Fin (n + 1 + 1)) :=
      Fin.snoc (fun i ↦ .of i.castSucc.castSucc) ((.of (Fin.last n).castSucc)⁻¹ * .of (Fin.last _))
    have ht (τ σ : Γ) (f : invariants 𝐏[k, H] φ hφ (n + 1)) :
        ι _ φ hφ q (Fin.snoc (Fin.snoc δ τ : Fin (n + 1) → Γ) σ) (substitute _ φ hφ t f) =
          ι _ φ hφ q (Fin.snoc δ (τ⁻¹ * σ)) f := by
      rw [ι_substitute]
      refine congrArg (fun γ ↦ ι _ φ hφ q γ f) <| funext fun i ↦ ?_
      induction i using Fin.lastCases <;> simp [t]
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ ↦ ?_
    have hcont : Continuous fun σ : Γ ↦
        (Fin.snoc (Fin.snoc δ τ : Fin (n + 1) → Γ) σ : Fin (n + 1 + 1) → Γ) := by fun_prop
    filter_upwards [(eventually_all_finset s).2 fun f _ ↦
      ((h _ (substitute _ φ hφ t f)).comp_continuous hcont).eventually_eq τ] with σ hσ
    have h₁ := hs (τ⁻¹ * σ) fun f hf ↦ by
      simpa only [Function.comp_apply, ht, inv_mul_cancel] using hσ f hf
    rw [map_mul, map_inv] at h₁
    exact (inv_mul_eq_one.1 h₁).symm

end TauCeti.InvariantWordAlgebra
