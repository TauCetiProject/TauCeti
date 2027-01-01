/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Opposite
public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Compact
public import TauCeti.Analysis.CStarAlgebra.Module.Self

/-!
# Equivariant Hilbert C⋆-modules

Let `α` be a point-norm continuous action of a topological group `G` on a C⋆-algebra `A`. An action
of `G` on a Hilbert C⋆-module `E` over `(A, α)` is a homomorphism `g ↦ (x ↦ g x)` into the
complex-linear automorphisms of `E` with norm-continuous orbits, such that
`⟪g x, g y⟫_A = α g ⟪x, y⟫_A`. It follows that `g (a • x) = α g a • g x` and that each `x ↦ g x`
is a complex-linear isometry, which need not be `A`-linear. Following the conventions of
`TauCeti.Analysis.CStarAlgebra.Module.Adjointable`, the coefficient action is written on the left;
for a right Hilbert `B`-module take `A = Bᵐᵒᵖ` with the action `TauCeti.CStarAction.op` of `Bᵐᵒᵖ`.

The group acts on the adjointable operators by conjugation, `g T = (x ↦ g (T (g⁻¹ x)))`. This
action preserves the module-compact operators. It need not have norm-continuous orbits.

## Main declarations

* `TauCeti.CStarModuleAction α E`: actions of `G` on `E` over `(A, α)`.
* `TauCeti.CStarModuleAction.trivial` (over the trivial action on `A`) and
  `TauCeti.CStarModuleAction.self` (the right module `B` over itself).
* `TauCeti.CStarModuleAction.operatorAction`: the action `T ↦ g T g⁻¹` on the adjointable
  operators, with `operatorAction_eq_iff`, `operatorAction_trivial`, `operatorAction_rankOne` and
  `operatorAction_mem_compactOperator_iff`.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Definition 20.1.1.
-/

public section

open CStarModule MulOpposite

namespace TauCeti

/-- An action of `G` on a Hilbert C⋆-module `E` over a C⋆-algebra `A` with an action `α` of `G`:
a homomorphism into the complex-linear automorphisms of `E` with norm-continuous orbits,
compatible through `α` with the inner product, hence also with the coefficient action
(`CStarModuleAction.map_smul_coeff`). -/
structure CStarModuleAction {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
    [PartialOrder A] (α : CStarAction G A) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SMul A E] [CStarModule A E] where
  /-- The homomorphism into complex-linear automorphisms. -/
  toMonoidHom : G →* (E ≃ₗ[ℂ] E)
  /-- The action intertwines the inner product through `α`. -/
  inner_map_map' : ∀ (g : G) (x y : E),
    inner A (toMonoidHom g x) (toMonoidHom g y) = α g (inner A x y)
  /-- Continuity of every orbit in the norm topology. -/
  continuous_orbit' : ∀ x : E, Continuous fun g => toMonoidHom g x

namespace CStarModuleAction

section Basic

variable {G A E : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A]
  {α : CStarAction G A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

instance instFunLike : FunLike (CStarModuleAction α E) G (E ≃ₗᵢ[ℂ] E) where
  coe ρ g :=
    { toLinearEquiv := ρ.toMonoidHom g
      norm_map' := fun x => by
        rw [norm_eq_sqrt_norm_inner_self (A := A), norm_eq_sqrt_norm_inner_self (A := A) (x := x),
          ρ.inner_map_map', StarAlgEquiv.norm_map] }
  coe_injective ρ σ h := by
    have : ρ.toMonoidHom = σ.toMonoidHom := MonoidHom.ext fun g =>
      LinearEquiv.ext fun x => DFunLike.congr_fun (congrFun h g) x
    cases ρ
    cases σ
    congr

variable (ρ : CStarModuleAction α E)

/-- Actions are determined by their values on group elements and vectors. -/
@[ext]
theorem ext {ρ σ : CStarModuleAction α E} (h : ∀ g x, ρ g x = σ g x) : ρ = σ :=
  DFunLike.ext _ _ fun g => LinearIsometryEquiv.ext (h g)

@[simp]
theorem toMonoidHom_apply (g : G) (x : E) : ρ.toMonoidHom g x = ρ g x :=
  (rfl)

@[simp]
theorem one_apply (x : E) : ρ 1 x = x := by
  simp [← toMonoidHom_apply]

/-- The group product acts by composition, with the right factor acting first. -/
theorem mul_apply (g h : G) (x : E) : ρ (g * h) x = ρ g (ρ h x) := by
  simp [← toMonoidHom_apply]

@[simp]
theorem inv_apply_apply (g : G) (x : E) : ρ g⁻¹ (ρ g x) = x := by
  rw [← mul_apply]
  simp

@[simp]
theorem apply_inv_apply (g : G) (x : E) : ρ g (ρ g⁻¹ x) = x := by
  rw [← mul_apply]
  simp

@[simp]
theorem symm_apply (g : G) (x : E) : (ρ g).symm x = ρ g⁻¹ x :=
  (ρ g).symm_apply_eq.mpr (ρ.apply_inv_apply g x).symm

@[simp]
theorem inner_map_map (g : G) (x y : E) : inner A (ρ g x) (ρ g y) = α g (inner A x y) :=
  ρ.inner_map_map' g x y

/-- The action intertwines the coefficient action through `α`: `g (a • x) = α g a • g x`. -/
@[simp]
theorem map_smul_coeff (g : G) (a : A) (x : E) : ρ g (a • x) = α g a • ρ g x :=
  CStarModule.map_smul_of_inner_eq (ρ.inner_map_map g) a x

/-- Moving a group element across the inner product: `⟪g x, y⟫_A = α g ⟪x, g⁻¹ y⟫_A`. -/
theorem inner_map_left (g : G) (x y : E) :
    inner A (ρ g x) y = α g (inner A x (ρ g⁻¹ y)) := by
  rw [← ρ.inner_map_map, apply_inv_apply]

/-- Moving a group element across the inner product: `⟪x, g y⟫_A = α g ⟪g⁻¹ x, y⟫_A`. -/
theorem inner_map_right (g : G) (x y : E) :
    inner A x (ρ g y) = α g (inner A (ρ g⁻¹ x) y) := by
  rw [← ρ.inner_map_map, apply_inv_apply]

/-- Every orbit is continuous in the norm topology. -/
theorem continuous_orbit (x : E) : Continuous fun g => ρ g x :=
  ρ.continuous_orbit' x

/-- Point-norm continuity implies joint continuity of the action. -/
@[fun_prop]
theorem continuous : Continuous fun p : G × E => ρ p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun g => (ρ g).isometry.lipschitzWith) ρ.continuous_orbit

/-- Apply an action to two continuously varying arguments. -/
@[fun_prop]
theorem continuous_apply {X : Type*} [TopologicalSpace X] {g : X → G} {x : X → E}
    (hg : Continuous g) (hx : Continuous x) : Continuous fun t => ρ (g t) (x t) :=
  ρ.continuous.comp (hg.prodMk hx)

variable (G A E) in
/-- The trivial action on a Hilbert C⋆-module over the trivial action on the coefficients. -/
def trivial : CStarModuleAction (CStarAction.trivial (G := G) (A := A)) E where
  toMonoidHom := 1
  inner_map_map' _ _ _ := by simp
  continuous_orbit' _ := by simpa using continuous_const

@[simp]
theorem trivial_apply (g : G) (x : E) : trivial G A E g x = x :=
  (rfl)

end Basic

section Self

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B]
  [StarOrderedRing B]

/-- The right Hilbert module `B` over itself (`CStarModule.instMulOpposite`) with the action `β`
itself, over the action `β.op` of `Bᵐᵒᵖ`. -/
def self (β : CStarAction G B) : CStarModuleAction β.op B where
  toMonoidHom :=
    { toFun g := (β g).toLinearEquiv
      map_one' := LinearEquiv.ext fun b => by simp
      map_mul' g h := LinearEquiv.ext fun b => by simp [CStarAction.mul_apply] }
  inner_map_map' g x y := MulOpposite.unop_injective <| by simp [map_mul, map_star]
  continuous_orbit' x := β.continuous_orbit x

@[simp]
theorem self_apply (β : CStarAction G B) (g : G) (b : B) : self β g b = β g b :=
  (rfl)

end Self

section Operator

variable {G A E : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A] [PartialOrder A]
  {α : CStarAction G A} [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  (ρ : CStarModuleAction α E)

/-- The action `T ↦ g T g⁻¹` of `G` on the adjointable operators induced by an action on `E`. -/
noncomputable def operatorAction :
    G →* (AdjointableMap A E E ≃⋆ₐ[ℂ] AdjointableMap A E E) where
  toFun g := (ρ g).conjAdjointableStarAlgEquiv (α g) (ρ.inner_map_map g)
  map_one' := StarAlgEquiv.ext fun T => AdjointableMap.ext fun x => by simp
  map_mul' g h := StarAlgEquiv.ext fun T => AdjointableMap.ext fun x => by simp [mul_apply]

@[simp]
theorem operatorAction_apply (g : G) (T : AdjointableMap A E E) (x : E) :
    ρ.operatorAction g T x = ρ g (T (ρ g⁻¹ x)) :=
  (LinearIsometryEquiv.conjAdjointableStarAlgEquiv_apply_apply ..).trans (by rw [symm_apply])

/-- Conjugating `T` by `g` gives `U` exactly when `g` intertwines `T` with `U`. -/
theorem operatorAction_eq_iff {g : G} {T U : AdjointableMap A E E} :
    ρ.operatorAction g T = U ↔ ∀ x, ρ g (T x) = U (ρ g x) := by
  refine ⟨fun h x => ?_, fun h => AdjointableMap.ext fun x => ?_⟩
  · simp [← h]
  · rw [operatorAction_apply, h, apply_inv_apply]

/-- Conjugation by a group element preserves the operator norm. -/
@[simp]
theorem norm_operatorAction (g : G) (T : AdjointableMap A E E) :
    ‖ρ.operatorAction g T‖ = ‖T‖ :=
  LinearIsometryEquiv.norm_conjAdjointableStarAlgEquiv ..

variable (G A E) in
@[simp]
theorem operatorAction_trivial : (trivial G A E).operatorAction = 1 :=
  MonoidHom.ext fun g => StarAlgEquiv.ext fun T => AdjointableMap.ext fun x => by simp

variable [StarOrderedRing A]

/-- Conjugating a rank-one operator: `g θ_{x,y} g⁻¹ = θ_{g x, g y}`. -/
@[simp]
theorem operatorAction_rankOne (g : G) (x y : E) :
    ρ.operatorAction g (AdjointableMap.rankOne A x y) =
      AdjointableMap.rankOne A (ρ g x) (ρ g y) :=
  LinearIsometryEquiv.conjAdjointableStarAlgEquiv_rankOne ..

/-- The action on the adjointable operators preserves the module-compact operators. -/
theorem operatorAction_mem_compactOperator (g : G) {T : AdjointableMap A E E}
    (hT : T ∈ AdjointableMap.compactOperator A E E) :
    ρ.operatorAction g T ∈ AdjointableMap.compactOperator A E E :=
  LinearIsometryEquiv.conjAdjointableStarAlgEquiv_mem_compactOperator _ _ _ hT

/-- An adjointable operator is module-compact if and only if its conjugate is. -/
@[simp]
theorem operatorAction_mem_compactOperator_iff (g : G) {T : AdjointableMap A E E} :
    ρ.operatorAction g T ∈ AdjointableMap.compactOperator A E E ↔
      T ∈ AdjointableMap.compactOperator A E E :=
  LinearIsometryEquiv.conjAdjointableStarAlgEquiv_mem_compactOperator_iff ..

end Operator

end CStarModuleAction

end TauCeti
