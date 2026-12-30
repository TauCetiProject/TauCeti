/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Index

/-!
# Crossed cocycles and their gauge action

Let a monoid `Γ` act on a group `H` through a homomorphism `α : Γ →* MulAut H`; `H` need not be
commutative. A **crossed cocycle** is a map `c : Γ → H` with

`c (γ * δ) = c γ * α γ (c δ)`,

and **gauge** by `h : H` is the map `(h • c) γ = h * c γ * (α γ h)⁻¹`. Gauge is an action of `H`
on crossed cocycles, and an `α`-equivariant homomorphism of coefficient groups sends crossed
cocycles to crossed cocycles compatibly with gauge. For trivial `α` crossed cocycles are exactly
the homomorphisms `Γ →* H`.

No topology is involved: the coefficient groups that occur are the groups of points `H^∨(B)` of a
group scheme on arbitrary coefficient algebras `B`, and the action is part of the data of the
semidirect product, so it is given as a homomorphism to `MulAut H`.

Related files:

* `TauCeti/GroupTheory/CrossedCocycle/Splitting.lean` identifies crossed cocycles for `β ∘ η`,
  where `η : Γ →* Q` and `β : Q →* MulAut H`, with the homomorphisms `Γ →* H ⋊[β] Q` lifting `η`,
  and, for `η` the identity of a group, with the splittings of the semidirect product. This is the
  underlying algebraic correspondence by which a Langlands parameter `Γ →* H^∨ ⋊ Γ` projecting to
  the identity of `Γ` is a crossed cocycle with values in the dual group `H^∨`.
* `TauCeti/GroupTheory/CrossedCocycle/NonabelianH1.lean` identifies the continuous crossed
  cocycles, for topological groups and an action `α` agreeing with a `MulDistribMulAction`, with
  the cocycles of `TauCeti.NonabelianH1`. When `Γ` is discrete every crossed cocycle is
  continuous, so all crossed cocycles are cocycles of `TauCeti.NonabelianH1`.
* `TauCeti/GroupTheory/CrossedCocycle/GaugeClass.lean` gives the change of coefficients on gauge
  classes along an equivariant isomorphism.

## Main definitions

* `TauCeti.CrossedCocycle α`: the crossed cocycles for the action `α : Γ →* MulAut H`.
* `TauCeti.CrossedCocycle.ker`: the kernel of a crossed cocycle of a group, that is, the subgroup of
  the elements at which it is trivial.
* `TauCeti.CrossedCocycle.instMulAction`: the gauge action of `H`.
* `TauCeti.CrossedCocycle.GaugeClass`: gauge orbits of crossed cocycles.
* `TauCeti.CrossedCocycle.comap`: restriction along a monoid homomorphism.
* `TauCeti.CrossedCocycle.comapOfEq`: restriction along `f`, for an action that is equal to the
  pulled-back action `α.comp f`.
* `TauCeti.CrossedCocycle.map`: change of coefficients along an equivariant homomorphism.
* `TauCeti.CrossedCocycle.mapEquiv`: change of coefficients along an equivariant isomorphism.
* `TauCeti.CrossedCocycle.instCommGroup`: the pointwise commutative group structure, for values in a
  commutative group.
* `TauCeti.CrossedCocycle.equivMonoidHom`: for the trivial action, crossed cocycles are
  homomorphisms.
* `TauCeti.CrossedCocycle.ofMonoidHom`: a homomorphism with values fixed by the action, as a
  crossed cocycle.
* `TauCeti.CrossedCocycle.toMonoidHom`: the homomorphism `γ ↦ f (c γ) * s γ`, for homomorphisms `f`
  and `s` with `s γ * f h = f (α γ h) * s γ`.
* `TauCeti.CrossedCocycle.conjInv`: the crossed cocycle `γ ↦ γ⁻¹` for conjugation.

## Main results

* `TauCeti.CrossedCocycle.finiteIndex_ker_iff`: the kernel has finite index exactly when the crossed
  cocycle takes finitely many values.
* `TauCeti.CrossedCocycle.action_apply_eq_pow_of_mul_eq_pow_mul`: the tame relation, for commutative
  values.
* `TauCeti.CrossedCocycle.map_smul`: change of coefficients commutes with gauge.
* `TauCeti.CrossedCocycle.map_id` and `TauCeti.CrossedCocycle.map_map`: change of coefficients
  is functorial.
* `TauCeti.CrossedCocycle.comapOfEq_id` and `TauCeti.CrossedCocycle.comapOfEq_comapOfEq`:
  restriction for equal actions is functorial.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §1.2 and §2.1.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.1.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.1.
-/

public section

namespace TauCeti

variable {Γ H : Type*} [Monoid Γ] [Group H]

/-- A **crossed cocycle** of `Γ` with values in `H` for the action `α : Γ →* MulAut H`: a map
`c : Γ → H` with `c (γ * δ) = c γ * α γ (c δ)`. For trivial `α` these are the homomorphisms
`Γ →* H` (`TauCeti.CrossedCocycle.equivMonoidHom`). -/
structure CrossedCocycle (α : Γ →* MulAut H) where
  /-- The underlying map of a crossed cocycle. -/
  toFun : Γ → H
  /-- The crossed cocycle identity `c (γ * δ) = c γ * α γ (c δ)`. -/
  map_mul' : ∀ γ δ : Γ, toFun (γ * δ) = toFun γ * α γ (toFun δ)

namespace CrossedCocycle

variable {α : Γ →* MulAut H}

instance : FunLike (CrossedCocycle α) Γ H where
  coe := toFun
  coe_injective c c' h := by
    cases c
    cases c'
    congr

@[ext]
theorem ext {c c' : CrossedCocycle α} (h : ∀ γ, c γ = c' γ) : c = c' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : Γ → H) (hf : ∀ γ δ : Γ, f (γ * δ) = f γ * α γ (f δ)) :
    ⇑(⟨f, hf⟩ : CrossedCocycle α) = f :=
  (rfl)

/-- The crossed cocycle identity. -/
theorem apply_mul (c : CrossedCocycle α) (γ δ : Γ) : c (γ * δ) = c γ * α γ (c δ) :=
  c.map_mul' γ δ

/-- A crossed cocycle takes the value `1` at `1`. -/
@[simp]
theorem apply_one (c : CrossedCocycle α) : c 1 = 1 := by
  simpa using c.apply_mul 1 1

/-- The value of a crossed cocycle at an inverse. -/
@[simp]
theorem apply_inv {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α) (γ : Γ) :
    c γ⁻¹ = α γ⁻¹ (c γ)⁻¹ := by
  refine (mul_eq_one_iff_eq_inv.mp ?_).trans (map_inv (α γ⁻¹) (c γ)).symm
  simpa using (c.apply_mul γ⁻¹ γ).symm

/-- The value of a crossed cocycle at the inverse conjugate `γ⁻¹ * x * γ`, transported by the action
of `γ`. -/
theorem action_apply_inv_mul_mul {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    (γ x : Γ) : α γ (c (γ⁻¹ * x * γ)) = (c γ)⁻¹ * c x * α x (c γ) := by
  simp [c.apply_mul, c.apply_inv, map_mul, mul_assoc]

/-- Two elements with the same action have the same value under a crossed cocycle exactly when the
value at their quotient is `1`. -/
theorem apply_mul_inv_eq_one_iff {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    {γ δ : Γ} (h : α γ = α δ) : c (γ * δ⁻¹) = 1 ↔ c γ = c δ := by
  simp [c.apply_mul, h, mul_inv_eq_one]

/-- A crossed cocycle is multiplicative on the powers of an element that acts trivially. -/
theorem apply_pow_of_eq_one (c : CrossedCocycle α) {τ : Γ} (hτ : α τ = 1) (n : ℕ) :
    c (τ ^ n) = c τ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, c.apply_mul, ih, hτ]

/-- The **kernel** of a crossed cocycle: the subgroup of the elements at which it is trivial. It
need not be normal. -/
def ker {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α) : Subgroup Γ where
  carrier := {γ | c γ = 1}
  one_mem' := c.apply_one
  mul_mem' {a b} (ha : c a = 1) (hb : c b = 1) := by simp [c.apply_mul, ha, hb]
  inv_mem' {a} (ha : c a = 1) := by simp [c.apply_inv, ha]

/-- Membership in `TauCeti.CrossedCocycle.ker`. -/
@[simp]
theorem mem_ker {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} {c : CrossedCocycle α}
    {γ : Γ} : γ ∈ c.ker ↔ c γ = 1 :=
  Iff.rfl

/-- Two elements are in the same left coset of the kernel of a crossed cocycle exactly when it takes
the same value at them. -/
theorem inv_mul_mem_ker_iff {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    {γ δ : Γ} : γ⁻¹ * δ ∈ c.ker ↔ c γ = c δ := by
  rw [mem_ker, c.apply_mul, c.apply_inv, ← map_mul, EmbeddingLike.map_eq_one_iff, inv_mul_eq_one]

/-- The kernel of a crossed cocycle has finite index exactly when the crossed cocycle takes finitely
many values. -/
theorem finiteIndex_ker_iff {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} {c : CrossedCocycle α} :
    c.ker.FiniteIndex ↔ (Set.range c).Finite := by
  have h : QuotientGroup.leftRel c.ker = Setoid.ker c := Setoid.ext fun _ _ ↦ by
    rw [QuotientGroup.leftRel_apply, c.inv_mul_mem_ker_iff, Setoid.ker_def]
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← Set.finite_coe_iff]
  exact ((Quotient.congrRight (Setoid.ext_iff.1 h)).trans
    (Setoid.quotientKerEquivRange c)).finite_iff

/-- **The tame relation for commutative values.** Let `F * τ = τ ^ q * F` and let `τ` act
trivially. Then the action of `F` on the value at `τ` is the `q`-th power. For the trivial action
this says that the value is killed by `q - 1`, and for the inversion that it is killed by `q + 1`.
-/
theorem action_apply_eq_pow_of_mul_eq_pow_mul {H : Type*} [CommGroup H] {α : Γ →* MulAut H}
    (c : CrossedCocycle α) {F τ : Γ} {q : ℕ} (h : F * τ = τ ^ q * F) (hτ : α τ = 1) :
    α F (c τ) = c τ ^ q := by
  have h1 := congrArg c h
  simpa [c.apply_mul, c.apply_pow_of_eq_one hτ, hτ, mul_comm (c F)] using h1

/-- The unit crossed cocycle `γ ↦ 1`. -/
instance : One (CrossedCocycle α) :=
  ⟨⟨fun _ ↦ 1, fun γ _ ↦ by simp⟩⟩

@[simp]
theorem one_apply (γ : Γ) : (1 : CrossedCocycle α) γ = 1 :=
  (rfl)

/-- The unit cocycle is trivial everywhere. -/
@[simp]
theorem ker_one {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} : (1 : CrossedCocycle α).ker = ⊤ := by
  ext
  simp

instance : Inhabited (CrossedCocycle α) :=
  ⟨1⟩

/-- With trivial coefficients, the unit crossed cocycle is the only one. -/
instance [Subsingleton H] : Subsingleton (CrossedCocycle α) :=
  ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-! ### The gauge action -/

/-- **Gauge** by `h : H` sends a crossed cocycle `c` to `γ ↦ h * c γ * (α γ h)⁻¹`. -/
instance : SMul H (CrossedCocycle α) where
  smul h c :=
    { toFun γ := h * c γ * (α γ h)⁻¹
      map_mul' γ δ := by
        simp [c.apply_mul, mul_assoc] }

@[simp]
theorem smul_apply (h : H) (c : CrossedCocycle α) (γ : Γ) :
    (h • c) γ = h * c γ * (α γ h)⁻¹ :=
  (rfl)

/-- The value of `c` times `α γ h` is `h` times the value of the gauge transform of `c` by
`h⁻¹`. -/
theorem mul_inv_smul_apply (h : H) (c : CrossedCocycle α) (γ : Γ) :
    h * (h⁻¹ • c) γ = c γ * α γ h := by
  simp [mul_assoc]

/-- **The pointwise criterion for gauge equivalence**: `c'` is the gauge transform of `c` by `h` if
and only if `c' γ * α γ h = h * c γ` for all `γ`. -/
theorem eq_smul_iff {c c' : CrossedCocycle α} {h : H} :
    c' = h • c ↔ ∀ γ, c' γ * α γ h = h * c γ := by
  simp only [CrossedCocycle.ext_iff, smul_apply, eq_mul_inv_iff_mul_eq]

/-- **The pointwise criterion for a coboundary**: `c` is the gauge transform of the unit cocycle by
`h` if and only if `c γ * α γ h = h` for all `γ`. -/
theorem eq_smul_one_iff {c : CrossedCocycle α} {h : H} :
    c = h • (1 : CrossedCocycle α) ↔ ∀ γ, c γ * α γ h = h := by
  simp only [eq_smul_iff, one_apply, mul_one]

/-- If `σ` acts trivially, then the gauge transform of a crossed cocycle `c` by its value `c σ` is
the conjugate of `c` by `σ`. -/
theorem apply_smul_apply_of_eq_one {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    {σ : Γ} (hσ : α σ = 1) (γ : Γ) : (c σ • c) γ = c (σ * γ * σ⁻¹) := by
  simp [apply_mul, apply_inv, hσ, mul_assoc]

/-- Gauge is an action of `H` on crossed cocycles. -/
instance instMulAction : MulAction H (CrossedCocycle α) where
  one_smul c := ext fun γ ↦ by simp
  mul_smul h k c := ext fun γ ↦ by simp [mul_assoc]

/-- Algebraic nonabelian first cohomology, the set of gauge orbits of crossed cocycles. -/
abbrev GaugeClass (α : Γ →* MulAut H) : Type _ :=
  MulAction.orbitRel.Quotient H (CrossedCocycle α)

/-! ### Change of coefficients -/

section Map

variable {H' H'' : Type*} [Group H'] [Group H''] {α' : Γ →* MulAut H'} {α'' : Γ →* MulAut H''}

/-- An `α`-equivariant homomorphism `f : H →* H'` sends crossed cocycles to crossed cocycles,
by `c ↦ f ∘ c`. -/
def map (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α) :
    CrossedCocycle α' where
  toFun γ := f (c γ)
  map_mul' γ δ := by rw [c.apply_mul, map_mul, hf]

@[simp]
theorem map_apply (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α)
    (γ : Γ) : c.map f hf γ = f (c γ) :=
  (rfl)

/-- A change of coefficients can only enlarge the kernel. -/
theorem ker_le_ker_map {Γ : Type*} [Group Γ] {α : Γ →* MulAut H} {α' : Γ →* MulAut H'}
    (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (c : CrossedCocycle α) :
    c.ker ≤ (c.map f hf).ker := fun γ hγ ↦ by
  rw [mem_ker, map_apply, mem_ker.1 hγ, _root_.map_one]

/-- Change of coefficients along the identity does nothing. -/
@[simp]
theorem map_id (c : CrossedCocycle α) : c.map (MonoidHom.id H) (fun _ _ ↦ rfl) = c :=
  ext fun _ ↦ by simp

/-- Successive changes of coefficients agree with the change along the composite. -/
@[simp]
theorem map_map (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (g : H' →* H'')
    (hg : ∀ γ x, g (α' γ x) = α'' γ (g x)) (c : CrossedCocycle α) :
    (c.map f hf).map g hg = c.map (g.comp f) (fun γ x ↦ by simp [hf, hg]) :=
  ext fun _ ↦ by simp

@[simp]
theorem map_one (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) :
    (1 : CrossedCocycle α).map f hf = 1 :=
  ext fun _ ↦ by simp

/-- Change of coefficients commutes with gauge. -/
@[simp]
theorem map_smul (f : H →* H') (hf : ∀ γ x, f (α γ x) = α' γ (f x)) (h : H)
    (c : CrossedCocycle α) : (h • c).map f hf = f h • c.map f hf :=
  ext fun _ ↦ by simp [hf]

/-- An `α`-equivariant isomorphism `e : H ≃* H'` identifies the crossed cocycles with values in `H`
with those with values in `H'`, by change of coefficients along `e` and `e.symm`. -/
def mapEquiv (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x)) :
    CrossedCocycle α ≃ CrossedCocycle α' where
  toFun c := c.map (e : H →* H') he
  invFun c := c.map (e.symm : H' →* H) fun γ x ↦ by simp [e.symm_apply_eq, he]
  left_inv c := ext fun _ ↦ by simp
  right_inv c := ext fun _ ↦ by simp

@[simp]
theorem mapEquiv_apply (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x)) (c : CrossedCocycle α)
    (γ : Γ) : mapEquiv e he c γ = e (c γ) :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x))
    (c : CrossedCocycle α') (γ : Γ) : (mapEquiv e he).symm c γ = e.symm (c γ) :=
  (rfl)

/-- Change of coefficients along an isomorphism commutes with gauge. -/
@[simp]
theorem mapEquiv_smul (e : H ≃* H') (he : ∀ γ x, e (α γ x) = α' γ (e x)) (h : H)
    (c : CrossedCocycle α) : mapEquiv e he (h • c) = e h • mapEquiv e he c :=
  map_smul (e : H →* H') he h c

end Map

/-! ### The commutative group of crossed cocycles with commutative values -/

section CommGroup

variable {A : Type*} [CommGroup A] {χ : Γ →* MulAut A}

/-- The pointwise product of crossed cocycles with values in a commutative group. -/
instance instMul : Mul (CrossedCocycle χ) where
  mul τ τ' :=
    { toFun γ := τ γ * τ' γ
      map_mul' γ δ := by rw [apply_mul, apply_mul, _root_.map_mul, mul_mul_mul_comm] }

@[simp]
theorem mul_apply (τ τ' : CrossedCocycle χ) (γ : Γ) : (τ * τ') γ = τ γ * τ' γ :=
  (rfl)

/-- The inverse of a crossed cocycle with values in a commutative group. -/
instance instInv : Inv (CrossedCocycle χ) where
  inv τ := τ.map invMonoidHom fun γ a ↦ by simp

@[simp]
theorem inv_apply (τ : CrossedCocycle χ) (γ : Γ) : τ⁻¹ γ = (τ γ)⁻¹ :=
  τ.map_apply invMonoidHom _ γ

instance instDiv : Div (CrossedCocycle χ) where
  div τ τ' := τ * τ'⁻¹

instance instPowNat : Pow (CrossedCocycle χ) ℕ where
  pow τ n := τ.map (α' := χ) (powMonoidHom n) fun γ a ↦ by simp

instance instPowInt : Pow (CrossedCocycle χ) ℤ where
  pow τ n := τ.map (α' := χ) (zpowGroupHom n) fun γ a ↦ by simp

@[simp]
theorem pow_apply (τ : CrossedCocycle χ) (n : ℕ) (γ : Γ) : (τ ^ n) γ = τ γ ^ n :=
  τ.map_apply (powMonoidHom n) _ γ

@[simp]
theorem zpow_apply (τ : CrossedCocycle χ) (n : ℤ) (γ : Γ) : (τ ^ n) γ = τ γ ^ n :=
  τ.map_apply (zpowGroupHom n) _ γ

/-- Division of crossed cocycles is multiplication by the pointwise inverse. -/
theorem div_def (τ τ' : CrossedCocycle χ) : τ / τ' = τ * τ'⁻¹ := rfl

@[simp]
theorem div_apply (τ τ' : CrossedCocycle χ) (γ : Γ) : (τ / τ') γ = τ γ / τ' γ := by
  rw [div_def, mul_apply, inv_apply, div_eq_mul_inv]

/-- The crossed cocycles with commutative values form a group under pointwise operations. -/
instance instCommGroup : CommGroup (CrossedCocycle χ) :=
  DFunLike.coe_injective.commGroup (fun τ : CrossedCocycle χ ↦ (τ : Γ → A))
    (funext one_apply) (fun τ σ ↦ funext (mul_apply τ σ)) (fun τ ↦ funext (inv_apply τ))
    (fun τ σ ↦ funext (div_apply τ σ)) (fun τ n ↦ funext (pow_apply τ n))
    (fun τ n ↦ funext (zpow_apply τ n))

end CommGroup

/-! ### Restriction -/

section Restriction

variable {Δ Θ : Type*} [Monoid Δ] [Monoid Θ]

/-- Restriction along `f` gives a crossed cocycle for the pulled-back action. -/
def comap (c : CrossedCocycle α) (f : Δ →* Γ) : CrossedCocycle (α.comp f) where
  toFun δ := c (f δ)
  map_mul' δ ε := by simpa only [map_mul, MonoidHom.comp_apply] using c.apply_mul (f δ) (f ε)

@[simp]
theorem comap_apply (c : CrossedCocycle α) (f : Δ →* Γ) (δ : Δ) :
    c.comap f δ = c (f δ) :=
  (rfl)

/-- The kernel of a restriction is the preimage of the kernel. -/
@[simp]
theorem ker_comap {Γ Δ : Type*} [Group Γ] [Group Δ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    (f : Δ →* Γ) : (c.comap f).ker = c.ker.comap f := by
  ext
  simp

@[simp]
theorem comap_id (c : CrossedCocycle α) : c.comap (MonoidHom.id Γ) = c :=
  ext fun _ ↦ rfl

@[simp]
theorem comap_comap (c : CrossedCocycle α) (f : Δ →* Γ) (g : Θ →* Δ) :
    (c.comap f).comap g = c.comap (f.comp g) :=
  ext fun δ ↦ by simp

@[simp]
theorem one_comap (f : Δ →* Γ) : (1 : CrossedCocycle α).comap f = 1 :=
  ext fun δ ↦ by simp

@[simp]
theorem comap_one (c : CrossedCocycle α) : c.comap (1 : Δ →* Γ) = 1 :=
  ext fun δ ↦ by simp

@[simp]
theorem comap_smul (c : CrossedCocycle α) (f : Δ →* Γ) (h : H) :
    (h • c).comap f = h • c.comap f :=
  ext fun δ ↦ by simp

/-- Restriction along a surjective homomorphism is injective. -/
theorem comap_injective {f : Δ →* Γ} (hf : Function.Surjective f) :
    Function.Injective fun c : CrossedCocycle α ↦ c.comap f :=
  fun c c' h ↦ ext fun γ ↦ by
    obtain ⟨δ, rfl⟩ := hf γ
    simpa using congr($h δ)

/-- Restriction commutes with equivariant change of coefficients. -/
@[simp]
theorem comap_map {K : Type*} [Group K] {β : Γ →* MulAut K} (c : CrossedCocycle α)
    (f : Δ →* Γ) (u : H →* K) (hu : ∀ γ x, u (α γ x) = β γ (u x)) :
    (c.map u hu).comap f = (c.comap f).map u (fun δ x ↦ hu (f δ) x) :=
  ext fun δ ↦ by simp

/-- Restriction along `f`, as a crossed cocycle for an action `β` that is equal to the pulled-back
action `α.comp f`. -/
def comapOfEq (c : CrossedCocycle α) (f : Δ →* Γ) {β : Δ →* MulAut H} (h : α.comp f = β) :
    CrossedCocycle β :=
  (c.comap f).map (MonoidHom.id H) fun δ x ↦ by simp [← h]

@[simp]
theorem comapOfEq_apply (c : CrossedCocycle α) (f : Δ →* Γ) {β : Δ →* MulAut H}
    (h : α.comp f = β) (δ : Δ) : c.comapOfEq f h δ = c (f δ) := by
  simp [comapOfEq]

/-- For the action `α.comp f` itself, `comapOfEq` is `comap`. -/
@[simp]
theorem comapOfEq_rfl (c : CrossedCocycle α) (f : Δ →* Γ) : c.comapOfEq f rfl = c.comap f :=
  ext fun δ ↦ by simp

/-- The kernel of a restriction for an equal action is the preimage of the kernel. -/
@[simp]
theorem ker_comapOfEq {Γ Δ : Type*} [Group Γ] [Group Δ] {α : Γ →* MulAut H} (c : CrossedCocycle α)
    (f : Δ →* Γ) {β : Δ →* MulAut H} (h : α.comp f = β) :
    (c.comapOfEq f h).ker = c.ker.comap f := by
  ext
  simp

/-- Restriction along the identity does nothing. This is not a `simp` lemma, because `simp` proves
it with `comapOfEq_rfl` and `comap_id`. -/
theorem comapOfEq_id (c : CrossedCocycle α) (h : α.comp (MonoidHom.id Γ) = α) :
    c.comapOfEq (MonoidHom.id Γ) h = c :=
  ext fun γ ↦ by simp

/-- Successive restrictions for equal actions agree with the restriction along the composite. -/
@[simp]
theorem comapOfEq_comapOfEq (c : CrossedCocycle α) (f : Δ →* Γ) {β : Δ →* MulAut H}
    (h : α.comp f = β) (g : Θ →* Δ) {β' : Θ →* MulAut H} (h' : β.comp g = β') :
    (c.comapOfEq f h).comapOfEq g h' =
      c.comapOfEq (f.comp g) (by rw [← MonoidHom.comp_assoc, h, h']) :=
  ext fun θ ↦ by simp

/-- A restriction, followed by a restriction for an equal action, is the restriction for the equal
action along the composite. -/
@[simp]
theorem comapOfEq_comap (c : CrossedCocycle α) (f : Δ →* Γ) (g : Θ →* Δ) {β : Θ →* MulAut H}
    (h : (α.comp f).comp g = β) :
    (c.comap f).comapOfEq g h = c.comapOfEq (f.comp g) (by rw [← MonoidHom.comp_assoc, h]) :=
  ext fun θ ↦ by simp

/-- A restriction for an equal action, followed by a restriction, is the restriction for the equal
action along the composite. -/
@[simp]
theorem comap_comapOfEq (c : CrossedCocycle α) (f : Δ →* Γ) {β : Δ →* MulAut H}
    (h : α.comp f = β) (g : Θ →* Δ) :
    (c.comapOfEq f h).comap g = c.comapOfEq (f.comp g) (by rw [← MonoidHom.comp_assoc, h]) :=
  ext fun θ ↦ by simp

/-- The restriction of the unit crossed cocycle for an equal action is the unit. -/
@[simp]
theorem one_comapOfEq (f : Δ →* Γ) {β : Δ →* MulAut H} (h : α.comp f = β) :
    (1 : CrossedCocycle α).comapOfEq f h = 1 :=
  ext fun δ ↦ by simp

/-- The restriction along the trivial homomorphism for an equal action is the unit. -/
@[simp]
theorem comapOfEq_one (c : CrossedCocycle α) {β : Δ →* MulAut H}
    (h : α.comp (1 : Δ →* Γ) = β) : c.comapOfEq (1 : Δ →* Γ) h = 1 :=
  ext fun δ ↦ by simp

/-- Restriction for an equal action along a surjective homomorphism is injective. -/
theorem comapOfEq_injective {f : Δ →* Γ} (hf : Function.Surjective f) {β : Δ →* MulAut H}
    (h : α.comp f = β) : Function.Injective fun c : CrossedCocycle α ↦ c.comapOfEq f h :=
  fun c c' hc ↦ ext fun γ ↦ by
    obtain ⟨δ, rfl⟩ := hf γ
    simpa using congr($hc δ)

/-- Restriction for an equal action commutes with gauge. -/
@[simp]
theorem comapOfEq_smul (c : CrossedCocycle α) (f : Δ →* Γ) {β : Δ →* MulAut H}
    (h : α.comp f = β) (x : H) : (x • c).comapOfEq f h = x • c.comapOfEq f h :=
  ext fun δ ↦ by simp [← h]

/-- Restriction for equal actions commutes with equivariant change of coefficients. This is not a
`simp` lemma, because the action `β` and the proof `h` do not occur in the left side. -/
theorem comapOfEq_map {K : Type*} [Group K] {α' : Γ →* MulAut K} (c : CrossedCocycle α)
    (f : Δ →* Γ) {β : Δ →* MulAut H} {β' : Δ →* MulAut K} (h : α.comp f = β)
    (h' : α'.comp f = β') (u : H →* K) (hu : ∀ γ x, u (α γ x) = α' γ (u x)) :
    (c.map u hu).comapOfEq f h' =
      (c.comapOfEq f h).map u (fun δ x ↦ by simp [← h, ← h', hu]) :=
  ext fun δ ↦ by simp

end Restriction

/-! ### Trivial action -/

/-- For the trivial action, crossed cocycles are exactly the homomorphisms `Γ →* H`. -/
def equivMonoidHom : CrossedCocycle (1 : Γ →* MulAut H) ≃ (Γ →* H) where
  toFun c :=
    { toFun := c
      map_one' := c.apply_one
      map_mul' γ δ := by rw [c.apply_mul, _root_.one_apply, MulAut.one_apply] }
  invFun f := ⟨f, fun γ δ ↦ by rw [map_mul, _root_.one_apply, MulAut.one_apply]⟩
  left_inv c := ext fun _ ↦ by simp only [coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  right_inv f := MonoidHom.ext fun _ ↦ by simp only [coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]

@[simp]
theorem equivMonoidHom_apply (c : CrossedCocycle (1 : Γ →* MulAut H)) (γ : Γ) :
    equivMonoidHom c γ = c γ :=
  (rfl)

@[simp]
theorem equivMonoidHom_symm_apply (f : Γ →* H) (γ : Γ) : equivMonoidHom.symm f γ = f γ :=
  (rfl)

/-! ### Homomorphisms with fixed values -/

/-- A homomorphism `c : Γ →* H` whose values are fixed by the action `α` is a crossed cocycle
for `α`. -/
def ofMonoidHom (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) : CrossedCocycle α where
  toFun := c
  map_mul' γ δ := by rw [map_mul, hc]

@[simp]
theorem ofMonoidHom_apply (c : Γ →* H) (hc : ∀ γ δ, α γ (c δ) = c δ) (γ : Γ) :
    ofMonoidHom c hc γ = c γ :=
  (rfl)

/-- For the trivial action, `TauCeti.CrossedCocycle.ofMonoidHom` is the inverse of
`TauCeti.CrossedCocycle.equivMonoidHom`. -/
theorem ofMonoidHom_eq_equivMonoidHom_symm (c : Γ →* H)
    (hc : ∀ γ δ, (1 : Γ →* MulAut H) γ (c δ) = c δ) :
    ofMonoidHom c hc = equivMonoidHom.symm c :=
  ext fun _ ↦ by simp

/-! ### The homomorphism attached to a crossed cocycle -/

section ToMonoidHom

variable {M : Type*} [Monoid M]

/-- Let `f : H →* M` and `s : Γ →* M` be homomorphisms with `s γ * f h = f (α γ h) * s γ`. A crossed
cocycle `c` for `α` gives the homomorphism `γ ↦ f (c γ) * s γ` from `Γ` to `M`. -/
def toMonoidHom (c : CrossedCocycle α) (f : H →* M) (s : Γ →* M)
    (hs : ∀ γ h, s γ * f h = f (α γ h) * s γ) : Γ →* M where
  toFun γ := f (c γ) * s γ
  map_one' := by simp
  map_mul' γ δ := by
    rw [c.apply_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (f (α γ (c δ))), ← hs]
    simp only [mul_assoc]

@[simp]
theorem toMonoidHom_apply (c : CrossedCocycle α) (f : H →* M) (s : Γ →* M)
    (hs : ∀ γ h, s γ * f h = f (α γ h) * s γ) (γ : Γ) :
    c.toMonoidHom f s hs γ = f (c γ) * s γ :=
  (rfl)

/-- The unit crossed cocycle gives the homomorphism `s`. -/
@[simp]
theorem toMonoidHom_one (f : H →* M) (s : Γ →* M) (hs : ∀ γ h, s γ * f h = f (α γ h) * s γ) :
    (1 : CrossedCocycle α).toMonoidHom f s hs = s :=
  MonoidHom.ext fun _ ↦ by simp

end ToMonoidHom

/-! ### The conjugation action -/

/-- A group acting on itself by conjugation has the crossed cocycle `γ ↦ γ⁻¹`. -/
def conjInv (G : Type*) [Group G] : CrossedCocycle (MulAut.conj : G →* MulAut G) where
  toFun γ := γ⁻¹
  map_mul' γ δ := by simp [mul_assoc]

@[simp]
theorem conjInv_apply {G : Type*} [Group G] (γ : G) : conjInv G γ = γ⁻¹ :=
  (rfl)

end CrossedCocycle

end TauCeti
