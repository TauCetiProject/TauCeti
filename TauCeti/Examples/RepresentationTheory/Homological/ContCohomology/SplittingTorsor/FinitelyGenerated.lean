/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.SplittingTorsor.FinitelyGenerated
public import Mathlib.Topology.Instances.ZMod

/-!
# A unipotent extension of `𝔽₂` by `𝔽₂` with nonzero discrete splitting class

Let `Γ = ℤ/2`, written multiplicatively, act on `B = 𝔽₂²` through the unipotent matrix
`σ = [[1, 1], [0, 1]]`, so that `σ • (x, y) = (x + y, y)`, and on `𝔽₂` trivially. Both carry the
discrete topology, and each is a separate type, so that its action is not confused with one Mathlib
already provides (the diagonal action on `𝔽₂ × 𝔽₂`, or the translation action
`Multiplicative.smul` of `ℤ/2` on `𝔽₂`). The inclusion
`x ↦ (x, 0)` of `A = 𝔽₂e₁` and the projection `(x, y) ↦ y` onto `C = B/A` form a short exact
sequence `0 → A → B → C → 0` of discrete `Γ`-modules. The additive section `c ↦ (0, c)` has
splitting cocycle `γ(σ) = id ∈ Hom(C, A)`, the sequence has no equivariant additive section, and so
its splitting class in the cohomology `H¹(Γ, Hom(C, A))` of the discrete module `Hom(C, A)` is
nonzero. By `TauCeti.ContCohomology.DiscreteShortExact.delta_eq_cup_discreteSplittingClass`, the
connecting maps of the sequence are cup products with this nonzero class.
-/

public section

namespace TauCeti.Examples.UnipotentSplittingClass

open ContCohomology DiscreteShortExact

/-- The line `𝔽₂`, on which `ℤ/2` will act trivially. -/
@[ext]
structure TrivialLine where
  /-- The coordinate. -/
  val : ZMod 2

namespace TrivialLine

/-- The coordinate, as an equivalence with `𝔽₂`. -/
def equiv : TrivialLine ≃ ZMod 2 where
  toFun := val
  invFun := mk

instance : AddCommGroup TrivialLine := equiv.addCommGroup

@[simp] theorem add_val (a b : TrivialLine) : (a + b).val = a.val + b.val := (rfl)

@[simp] theorem sub_val (a b : TrivialLine) : (a - b).val = a.val - b.val := (rfl)

@[simp] theorem zero_val : (0 : TrivialLine).val = 0 := (rfl)

instance : Finite TrivialLine := .of_equiv _ equiv.symm

instance : TopologicalSpace TrivialLine := ⊥

instance : DiscreteTopology TrivialLine := ⟨rfl⟩

/-- The trivial action of `ℤ/2`. -/
instance : DistribMulAction (Multiplicative (ZMod 2)) TrivialLine where
  smul _ c := c
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] theorem smul_eq_self (g : Multiplicative (ZMod 2)) (c : TrivialLine) : g • c = c := (rfl)

instance : ContinuousSMul (Multiplicative (ZMod 2)) TrivialLine := ⟨continuous_of_discreteTopology⟩

end TrivialLine

/-- The plane `𝔽₂²`, on which `ℤ/2` will act through the unipotent matrix `[[1, 1], [0, 1]]`. -/
@[ext]
structure UnipotentPlane where
  /-- The first coordinate. -/
  x : ZMod 2
  /-- The second coordinate. -/
  y : ZMod 2

namespace UnipotentPlane

/-- The coordinates, as an equivalence with `𝔽₂²`. -/
def equivProd : UnipotentPlane ≃ ZMod 2 × ZMod 2 where
  toFun b := (b.x, b.y)
  invFun p := ⟨p.1, p.2⟩

instance : AddCommGroup UnipotentPlane := equivProd.addCommGroup

@[simp] theorem add_x (a b : UnipotentPlane) : (a + b).x = a.x + b.x := (rfl)

@[simp] theorem add_y (a b : UnipotentPlane) : (a + b).y = a.y + b.y := (rfl)

@[simp] theorem sub_x (a b : UnipotentPlane) : (a - b).x = a.x - b.x := (rfl)

@[simp] theorem sub_y (a b : UnipotentPlane) : (a - b).y = a.y - b.y := (rfl)

@[simp] theorem zero_x : (0 : UnipotentPlane).x = 0 := (rfl)

@[simp] theorem zero_y : (0 : UnipotentPlane).y = 0 := (rfl)

instance : TopologicalSpace UnipotentPlane := ⊥

instance : DiscreteTopology UnipotentPlane := ⟨rfl⟩

/-- The unipotent action `g • (x, y) = (x + a y, y)`, where `g` is the image of `a ∈ 𝔽₂`. -/
instance : SMul (Multiplicative (ZMod 2)) UnipotentPlane where
  smul g b := ⟨b.x + g.toAdd * b.y, b.y⟩

@[simp] theorem smul_x (g : Multiplicative (ZMod 2)) (b : UnipotentPlane) :
    (g • b).x = b.x + g.toAdd * b.y := (rfl)

@[simp] theorem smul_y (g : Multiplicative (ZMod 2)) (b : UnipotentPlane) :
    (g • b).y = b.y := (rfl)

instance : DistribMulAction (Multiplicative (ZMod 2)) UnipotentPlane where
  one_smul b := by ext <;> simp
  mul_smul g h b := by ext <;> simp only [smul_x, smul_y, toAdd_mul]; ring
  smul_zero g := by ext <;> simp
  smul_add g b b' := by ext <;> simp only [smul_x, smul_y, add_x, add_y]; ring

instance : ContinuousSMul (Multiplicative (ZMod 2)) UnipotentPlane :=
  ⟨continuous_of_discreteTopology⟩

end UnipotentPlane

open UnipotentPlane

/-- The inclusion `x ↦ (x, 0)` of the first coordinate axis. -/
def inclFst : TrivialLine →+ UnipotentPlane where
  toFun a := ⟨a.val, 0⟩
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] theorem inclFst_apply (a : TrivialLine) : inclFst a = ⟨a.val, 0⟩ := (rfl)

/-- The inclusion `y ↦ (0, y)` of the second coordinate axis. -/
def inclSnd : TrivialLine →+ UnipotentPlane where
  toFun c := ⟨0, c.val⟩
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] theorem inclSnd_apply (c : TrivialLine) : inclSnd c = ⟨0, c.val⟩ := (rfl)

/-- The second coordinate `(x, y) ↦ y`. -/
def projSnd : UnipotentPlane →+ TrivialLine where
  toFun b := ⟨b.y⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem projSnd_apply (b : UnipotentPlane) : projSnd b = ⟨b.y⟩ := (rfl)

/-- The short exact sequence `0 → 𝔽₂ → 𝔽₂² → 𝔽₂ → 0`, `x ↦ (x, 0)` and `(x, y) ↦ y`, of discrete
`ℤ/2`-modules, with `ℤ/2` acting on the plane through `[[1, 1], [0, 1]]` and trivially on the
line. -/
def unipotentExtension :
    DiscreteShortExact (Multiplicative (ZMod 2)) TrivialLine UnipotentPlane TrivialLine where
  incl := inclFst
  proj := projSnd
  incl_equivariant g a := by ext <;> simp
  proj_equivariant g b := by simp
  incl_injective a b h := TrivialLine.ext (congrArg UnipotentPlane.x h)
  proj_surjective c := ⟨inclSnd c, by simp⟩
  exact b := ⟨fun h => ⟨⟨b.x⟩, by
      have hy : b.y = 0 := congrArg TrivialLine.val h
      ext <;> simp [hy]⟩,
    by rintro ⟨a, rfl⟩; ext; simp⟩

@[simp] theorem unipotentExtension_incl : unipotentExtension.incl = inclFst := (rfl)

@[simp] theorem unipotentExtension_proj : unipotentExtension.proj = projSnd := (rfl)

/-- The additive section `c ↦ (0, c)` of the projection. -/
def zeroSection : unipotentExtension.AddSection := ⟨inclSnd, fun _ => by simp⟩

@[simp] theorem zeroSection_apply (c : TrivialLine) : zeroSection c = ⟨0, c.val⟩ := (rfl)

/-- **The splitting cocycle of `c ↦ (0, c)` at the generator is the identity of `𝔽₂`**:
`γ(σ)(c) = σ • (0, σ⁻¹ • c) - (0, c) = (c, 0)`. -/
theorem splittingCocycle_zeroSection_ofAdd_one :
    unipotentExtension.splittingCocycle zeroSection (Multiplicative.ofAdd 1) =
      PointwiseHom.of _ (AddMonoidHom.id TrivialLine) := by
  refine PointwiseHom.ext fun c => unipotentExtension.incl_injective ?_
  rw [incl_splittingCocycle_apply]
  ext <;> simp

/-- **The unipotent extension has no equivariant additive section**: a section sends `1` to some
`(t, 1)`, which `σ` moves to `(t + 1, 1)`. -/
theorem not_exists_equivariant_addSection :
    ¬ ∃ s : unipotentExtension.AddSection,
      ∀ (g : Multiplicative (ZMod 2)) (c : TrivialLine), s (g • c) = g • s c := by
  rintro ⟨s, hs⟩
  have hy : (s ⟨1⟩).y = 1 := congrArg TrivialLine.val (s.proj_apply ⟨1⟩)
  have h := congrArg UnipotentPlane.x (hs (Multiplicative.ofAdd 1) ⟨1⟩)
  rw [TrivialLine.smul_eq_self, smul_x, hy, toAdd_ofAdd, mul_one] at h
  -- `h` reads `t = t + 1` in `𝔽₂`
  exact absurd h (by generalize (s ⟨1⟩).x = t; revert t; decide)

instance : Nonempty unipotentExtension.AddSection := ⟨zeroSection⟩

/-- **The discrete splitting class of the unipotent extension is nonzero** in
`H¹(ℤ/2, Hom(𝔽₂, 𝔽₂))`. -/
theorem discreteSplittingClass_ne_zero : unipotentExtension.discreteSplittingClass ≠ 0 := by
  rw [Ne, discreteSplittingClass_eq_zero_iff]
  exact not_exists_equivariant_addSection

end TauCeti.Examples.UnipotentSplittingClass
