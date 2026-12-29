/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
public import TauCeti.Algebra.AlgebraicGroup.InvariantWord.ClosedOrbit
import TauCeti.GroupTheory.CrossedCocycle.Continuous

/-!
# Locally constant lifts and locally constant invariants

Let `G = Spec H` be a linearly reductive affine group of finite type over an algebraically closed
field `k`, let a group `Q` act on `G`, and let `q : Γ →* Q` be a homomorphism from a group with a
topology. This file compares two topological conditions on a crossed cocycle `c` of `Γ` with values
in `G(k)`:

* the lift `γ ↦ (c γ, q γ)` to `G(k) ⋊ Q` is locally constant;
* the values of the invariants of `c` at tuples of elements of `Γ` are locally constant functions of
  the tuple.

If translations of `Γ` are continuous, then the first condition says that the kernel of the lift is
open. The second condition is a condition on the character of the invariant word algebra that `c`
gives. It follows from the first, for every group functor and every coefficient algebra. The
converse needs a condition on `c`, because a character does not determine a crossed cocycle: a
homomorphism from `Γ` to the additive group of `k` gives a unipotent representation of dimension
`2`. Its invariants are constant, but its kernel need not be open.

The condition here is that there is a tuple `δ` in `Γ` such that `c ∘ δ` has a closed orbit, and
such that each gauge transformation that fixes the values of `c` at `δ` fixes `c`. The theorem
`TauCeti.crossedCocycleFunctor.exists_hasClosedGaugeOrbit_and_forall_smul_eq` gives such a tuple if
each tuple is a part of a tuple with a closed orbit.

If translations of `Γ` are continuous, then for the converse it is sufficient to know the invariants
of the tuples `(δ, σ)` for `σ` near `1`, because finitely many of them detect the kernel of the
lift. There is no condition on `q`: the invariants also see the image of `σ` in `Q`.

An L-parameter with values in `k` is a crossed cocycle that is a condensed family of points. If `k`
is discrete, `Γ` is locally compact and `q` is locally constant, then this condition on `c` is also
equivalent to the second condition.

## Main results

* `IsLocallyConstant.evalCocycle_ι`: the invariants of a locally constant lift are locally constant.
* `TauCeti.InvariantWordAlgebra.isOpen_ker_toSemidirectHom`: the kernel of the lift is open if the
  invariants of `(δ, σ)` are constant for `σ` near `1`.
* `InvariantWordAlgebra.isLocallyConstant_toSemidirectHom_iff_forall_isLocallyConstant_evalCocycle`:
  the lift is locally constant if and only if the invariants are locally constant.
* `TauCeti.InvariantWordAlgebra.isCondensedFamily_iff_forall_isLocallyConstant_evalCocycle`: a
  crossed cocycle is a condensed family if and only if the invariants are locally constant.

## References

* G. Böckle, M. Harris, C. Khare, J. Thorne, *$\widehat{G}$-local systems on smooth projective
  curves are potentially automorphic*, arXiv:1609.03491, Proposition 4.7.
* J. Quast, *Deformations of G-valued pseudocharacters*, Theorem 3.7.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.3.
-/

public section

open CategoryTheory Filter Topology

universe u v w a b

namespace TauCeti.InvariantWordAlgebra

open crossedCocycleFunctor

/-- **The invariants of a locally constant lift are locally constant.** If the lift
`γ ↦ (c γ, q γ)` is locally constant, then the value of each invariant is a locally constant
function of the tuple. -/
theorem _root_.IsLocallyConstant.evalCocycle_ι {k : Type u} [CommRing k] {Q : Type v} [Group Q]
    {N : CommAlgCat.{a} k ⥤ GrpCat.{b}} {φ : ∀ R, Q →* MulAut (N.obj R)}
    {hφ : ∀ ⦃R T : CommAlgCat.{a} k⦄ (f : R ⟶ T) (q : Q) (n : N.obj R),
      N.map f (φ R q n) = φ T q (N.map f n)}
    {Γ : Type w} [Group Γ] [TopologicalSpace Γ] {q : Γ →* Q} {R : CommAlgCat.{a} k}
    {c : CrossedCocycle ((φ R).comp q)} (h : IsLocallyConstant c.toSemidirectHom) {m : ℕ}
    (f : invariants N φ hφ m) :
    IsLocallyConstant fun γ : Fin m → Γ ↦ evalCocycle c (ι N φ hφ q γ f) := by
  let t (i : Fin m) : LocallyConstant (Fin m → Γ) ((points N φ hφ).obj R) :=
    ⟨_, h.comp_continuous (continuous_apply i)⟩
  simp only [InvariantWordAlgebra.evalCocycle_ι]
  -- The value of `LocallyConstant.unflip t` at `γ` is the tuple of the `t i γ` by definition.
  exact (LocallyConstant.unflip t).isLocallyConstant.comp (f.val R)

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
reductive and of finite type. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and
such that each gauge transformation that fixes the values of `c` at `δ` fixes `c`. If the value of
each invariant at the tuple `(δ, σ)` is constant for `σ` near `1`, then the kernel of the lift
`γ ↦ (c γ, q γ)` is open. -/
theorem isOpen_ker_toSemidirectHom [SeparatelyContinuousMul Γ]
    (h : ∀ f : invariants _ φ hφ (n + 1), ∀ᶠ σ in 𝓝 1,
      evalCocycle c (ι _ φ hφ q (Fin.snoc δ σ) f) = evalCocycle c (ι _ φ hφ q (Fin.snoc δ 1) f)) :
    IsOpen (c.toSemidirectHom.ker : Set Γ) := by
  obtain ⟨s, hs⟩ :=
    exists_finset_forall_toSemidirectHom_eq_one c hH.isGeometricallyReductive hδ hstab
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [(eventually_all_finset s).2 fun f _ ↦ h f] with σ hσ
  exact MonoidHom.mem_ker.2 (hs σ hσ)

/-- **The lift is locally constant if and only if the invariants are.** Let `Spec H` be linearly
reductive and of finite type. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and
such that each gauge transformation that fixes the values of `c` at `δ` fixes `c`. The lift
`γ ↦ (c γ, q γ)` is locally constant if and only if the value of each invariant is a locally
constant function of the tuple.

The multiplication of `Γ` need not be continuous. -/
theorem isLocallyConstant_toSemidirectHom_iff_forall_isLocallyConstant_evalCocycle :
    IsLocallyConstant c.toSemidirectHom ↔ ∀ (m : ℕ) (f : invariants _ φ hφ m),
      IsLocallyConstant fun γ : Fin m → Γ ↦ evalCocycle c (ι _ φ hφ q γ f) := by
  refine ⟨fun h _ f ↦ h.evalCocycle_ι f, fun h ↦ ?_⟩
  obtain ⟨s, hs⟩ :=
    exists_finset_forall_toSemidirectHom_eq_one c hH.isGeometricallyReductive hδ hstab
  -- To compare the lift at `σ` and at `τ`, apply the detection of the kernel to `τ⁻¹ * σ`. The
  -- invariants of `(δ, τ⁻¹ * σ)` are invariants of `(δ, τ, σ)`,
  -- by the words `t`.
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

/-- **Discrete coefficients: the invariants decide continuity.** Let `k` be discrete and let
`Spec H` be linearly reductive and of finite type. Let `Γ` be locally compact, and let `q` be
locally constant. Let `δ` be a tuple in `Γ` such that `c ∘ δ` has a closed orbit, and such that each
gauge transformation that fixes the values of `c` at `δ` fixes `c`. Then `c` is a condensed family,
as an L-parameter has to be, if and only if the value of each invariant is a locally constant
function of the tuple. -/
theorem isCondensedFamily_iff_forall_isLocallyConstant_evalCocycle [WeaklyLocallyCompactSpace Γ]
    [TopologicalSpace k] [DiscreteTopology k] (hq : IsLocallyConstant q) :
    IsCondensedFamily (R := k) (H := H) (A := k) c ↔ ∀ (m : ℕ) (f : invariants _ φ hφ m),
      IsLocallyConstant fun γ : Fin m → Γ ↦ evalCocycle c (ι _ φ hφ q γ f) := by
  rw [← isLocallyConstant_toSemidirectHom_iff_forall_isLocallyConstant_evalCocycle c hδ hstab hH,
    c.isLocallyConstant_toSemidirectHom_iff, and_iff_left hq]
  exact isCondensedFamily_iff_isLocallyConstant_of_isOpen_torsionOf fun _ ↦ isOpen_discrete _

end TauCeti.InvariantWordAlgebra
