/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod

import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# The generic full-Cartan Lie carrier

The carrier $`Y \times (\Phi \to_0 \mathbb{Z})`, for an abelian Cartan group $`Y` and a root
index type $`\Phi`, is shared by two $`\mathbb{Z}`-Lie algebra constructions.
{name (scope := "TauCeti.Algebra.Lie.Chevalley.Basic")}`RootPairing.ChevalleyLieAlgebra` uses it
for the cocharacter group $`Y` of a root datum.
{name (scope := "TauCeti.Algebra.Lie.NormTwoShell.FullCartan.Basic")}`Matrix.FullShellLieAlgebra`
uses it for the norm-two shell of an integer Gram matrix $`B`, where $`Y` may retain central
directions and torsion with no chosen splitting; there its bracket is a Lie ring when $`B` is
positive definite with even diagonal.
This file factors out {forward}`TauCeti.FullCartan`, {forward}`TauCeti.FullCartan.cartan`,
{forward}`TauCeti.FullCartan.root`, {forward}`TauCeti.FullCartan.linearMap_ext`,
{forward}`TauCeti.FullCartan.bracketBilin`, and generator-reduction Lie axioms
({forward}`TauCeti.FullCartan.bracketBilin_skew`, {forward}`TauCeti.FullCartan.bracketBilin_self`,
{forward}`TauCeti.FullCartan.bracketBilin_jacobi`,
{forward}`TauCeti.FullCartan.bracketBilin_leibniz`).
It also provides the scalar-extension coordinates {forward}`TauCeti.FullCartan.baseChangeEquiv`
of any {lean}`ℤ`-module identified with $`Y \times (\Phi \to_0 \mathbb{Z})`, which describe
$`A \otimes_{\mathbb{Z}} L` for both Lie algebras $`L` above and every ring $`A`.

## References

* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., Part II, Chapter 1.
-/

public section

namespace TauCeti

/-- *Generic full-Cartan Lie carrier* {lean}`Y × (Φ →₀ ℤ)` combining an abelian Cartan group
{lean}`Y` with one free {lean}`ℤ`-line for each root index in {lean}`Φ`. -/
@[expose] def FullCartan (Y Φ : Type*) : Type _ := Y × (Φ →₀ ℤ)

namespace FullCartan

variable (Y Φ : Type*) [AddCommGroup Y]

noncomputable instance instAddCommGroup : AddCommGroup (FullCartan Y Φ) :=
  inferInstanceAs (AddCommGroup (Y × (Φ →₀ ℤ)))

/-- Identification of {lean}`FullCartan Y Φ` with its underlying product {lean}`Y × (Φ →₀ ℤ)`. -/
noncomputable def equivProd : FullCartan Y Φ ≃ₗ[ℤ] Y × (Φ →₀ ℤ) := LinearEquiv.refl ℤ _

/--
The {lean}`ℤ`-linear embedding of {lean}`Y` into {lean}`FullCartan Y Φ` sending $`y \in Y` to its
Cartan generator $`H_y`, represented by $`(y, 0)`.
-/
noncomputable def cartan : Y →ₗ[ℤ] FullCartan Y Φ :=
  (equivProd Y Φ).symm.toLinearMap ∘ₗ LinearMap.inl ℤ Y (Φ →₀ ℤ)

/-- The root generator $`e_a` attached to $`a \in \Phi`. -/
noncomputable def root (a : Φ) : FullCartan Y Φ := (equivProd Y Φ).symm (0, Finsupp.single a 1)

variable {Y Φ}

@[simp] theorem equivProd_cartan (y : Y) : equivProd Y Φ (cartan Y Φ y) = (y, 0) := by simp [cartan]

@[simp] theorem equivProd_root (a : Φ) : equivProd Y Φ (root Y Φ a) = (0, Finsupp.single a 1) := by
  simp [root]

/-- The Cartan embedding {lean}`cartan Y Φ` is injective. -/
theorem cartan_injective : Function.Injective (cartan Y Φ) := fun _ _ h ↦ by
  simpa using congrArg (fun u ↦ (equivProd Y Φ u).1) h

/-- Every root generator {lean}`root Y Φ a` is nonzero. -/
theorem root_ne_zero (a : Φ) : root Y Φ a ≠ 0 := fun h ↦ by
  simpa using congrArg (fun u ↦ (equivProd Y Φ u).2 a) h

/--
Two {lean}`ℤ`-linear maps out of {lean}`FullCartan Y Φ` agree once they agree on all Cartan and
root generators.
-/
theorem linearMap_ext {N : Type*} [AddCommGroup N] {f g : FullCartan Y Φ →ₗ[ℤ] N}
    (hc : ∀ y, f (cartan Y Φ y) = g (cartan Y Φ y))
    (hr : ∀ a, f (root Y Φ a) = g (root Y Φ a)) : f = g := by
  have key : f ∘ₗ (equivProd Y Φ).symm.toLinearMap = g ∘ₗ (equivProd Y Φ).symm.toLinearMap :=
    LinearMap.prod_ext (LinearMap.ext hc) (Finsupp.lhom_ext' fun a ↦ LinearMap.ext_ring (hr a))
  simpa using congr($key ∘ₗ (equivProd Y Φ).toLinearMap)

private noncomputable def cartanAction (w : Φ → Y →ₗ[ℤ] ℤ) :
    Y →ₗ[ℤ] (Φ →₀ ℤ) →ₗ[ℤ] FullCartan Y Φ :=
  (Finsupp.linearCombination ℤ fun b ↦ (w b).smulRight (root Y Φ b)).flip

private noncomputable def rootPart (rb : Φ → Φ → FullCartan Y Φ) :
    (Φ →₀ ℤ) →ₗ[ℤ] (Φ →₀ ℤ) →ₗ[ℤ] FullCartan Y Φ :=
  Finsupp.linearCombination ℤ fun a ↦ Finsupp.linearCombination ℤ fun b ↦ rb a b

/--
*The {lean}`ℤ`-bilinear bracket on {lean}`FullCartan Y Φ`* determined by root weights
{lean}`w : Φ → Y →ₗ[ℤ] ℤ` and a root-generator bracket {lean}`rb : Φ → Φ → FullCartan Y Φ`:
$$`[H_y, H_z] = 0, \quad [H_y, e_b] = w_b(y)\, e_b, \quad [e_a, H_z] = -w_a(z)\, e_a, \quad
[e_a, e_b] = \mathrm{rb}(a, b).`
-/
noncomputable def bracketBilin (w : Φ → Y →ₗ[ℤ] ℤ) (rb : Φ → Φ → FullCartan Y Φ) :
    FullCartan Y Φ →ₗ[ℤ] FullCartan Y Φ →ₗ[ℤ] FullCartan Y Φ :=
  let fst := LinearMap.fst ℤ Y (Φ →₀ ℤ) ∘ₗ (equivProd Y Φ).toLinearMap
  let snd := LinearMap.snd ℤ Y (Φ →₀ ℤ) ∘ₗ (equivProd Y Φ).toLinearMap
  (cartanAction w).compl₁₂ fst snd - ((cartanAction w).compl₁₂ fst snd).flip +
    (rootPart rb).compl₁₂ snd snd

@[simp] theorem bracketBilin_cartan_cartan (w : Φ → Y →ₗ[ℤ] ℤ) (rb : Φ → Φ → FullCartan Y Φ)
    (y z : Y) : bracketBilin w rb (cartan Y Φ y) (cartan Y Φ z) = 0 := by simp [bracketBilin]

@[simp] theorem bracketBilin_cartan_root (w : Φ → Y →ₗ[ℤ] ℤ) (rb : Φ → Φ → FullCartan Y Φ) (y : Y)
    (b : Φ) : bracketBilin w rb (cartan Y Φ y) (root Y Φ b) = w b y • root Y Φ b := by
  simp [bracketBilin, cartanAction]

@[simp] theorem bracketBilin_root_cartan (w : Φ → Y →ₗ[ℤ] ℤ) (rb : Φ → Φ → FullCartan Y Φ) (a : Φ)
    (z : Y) : bracketBilin w rb (root Y Φ a) (cartan Y Φ z) = -(w a z • root Y Φ a) := by
  simp [bracketBilin, cartanAction]

@[simp] theorem bracketBilin_root_root (w : Φ → Y →ₗ[ℤ] ℤ) (rb : Φ → Φ → FullCartan Y Φ) (a b : Φ) :
    bracketBilin w rb (root Y Φ a) (root Y Φ b) = rb a b := by simp [bracketBilin, rootPart]

attribute [irreducible] bracketBilin

variable {w : Φ → Y →ₗ[ℤ] ℤ} {rb : Φ → Φ → FullCartan Y Φ}

/--
Antisymmetry of {lean}`bracketBilin w rb` once {lean}`rb` is antisymmetric on root generators.
-/
theorem bracketBilin_skew (hswap : ∀ a b, rb b a = -rb a b) (x y : FullCartan Y Φ) :
    bracketBilin w rb y x = -bracketBilin w rb x y := by
  have key : (bracketBilin w rb).flip = -bracketBilin w rb :=
    linearMap_ext (fun _ ↦ linearMap_ext (by simp) (by simp))
      fun a ↦ linearMap_ext (by simp) fun b ↦ by simp [hswap a b]
  simpa using congr($key x y)

/--
Alternation {lean}`bracketBilin w rb x x = 0` once {lean}`rb` is antisymmetric and vanishes on
repeated root generators (allowing $`2`-torsion in {lean}`Y`).
-/
theorem bracketBilin_self (hswap : ∀ a b, rb b a = -rb a b) (hself : ∀ a, rb a a = 0)
    (x : FullCartan Y Φ) : bracketBilin w rb x x = 0 := by
  let q : FullCartan Y Φ →+ FullCartan Y Φ :=
    { toFun u := bracketBilin w rb u u, map_zero' := by simp
      map_add' u v := by
        simp only [map_add, LinearMap.add_apply, bracketBilin_skew hswap u v]; abel }
  exact congr($(linearMap_ext (f := q.toIntLinearMap) (g := 0) (by simp [q])
    fun a ↦ by simp [q, hself a]) x)

section Jacobi

variable (hswap : ∀ a b, rb b a = -rb a b)
  (hweight : ∀ y a b, bracketBilin w rb (cartan Y Φ y) (rb a b) = (w a y + w b y) • rb a b)
  (hjacobi : ∀ a b c, bracketBilin w rb (root Y Φ a) (rb b c) +
    bracketBilin w rb (root Y Φ b) (rb c a) + bracketBilin w rb (root Y Φ c) (rb a b) = 0)
include hswap hweight hjacobi

private theorem jacobi_gen_gen (u v : Y ⊕ Φ) (z : FullCartan Y Φ) :
    let gen := Sum.elim (cartan Y Φ) (root Y Φ)
    bracketBilin w rb (gen u) (bracketBilin w rb (gen v) z) +
      bracketBilin w rb (gen v) (bracketBilin w rb z (gen u)) +
      bracketBilin w rb z (bracketBilin w rb (gen u) (gen v)) = 0 := by
  intro gen
  have key : bracketBilin w rb (gen u) ∘ₗ bracketBilin w rb (gen v) +
      bracketBilin w rb (gen v) ∘ₗ (bracketBilin w rb).flip (gen u) +
      (bracketBilin w rb).flip (bracketBilin w rb (gen u) (gen v)) = 0 := by
    refine linearMap_ext (fun y ↦ ?_) fun c ↦ ?_ <;>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply,
        LinearMap.zero_apply] <;>
      rcases u with y₁ | a <;> rcases v with y₂ | b <;>
      simp only [gen, Sum.elim_inl, Sum.elim_inr, bracketBilin_cartan_cartan,
        bracketBilin_cartan_root, bracketBilin_root_cartan, bracketBilin_root_root, hweight,
        map_smul, map_neg, map_zero]
    all_goals try module
    · rw [hswap a b]; module
    · rw [hswap b c]; module
    · rw [hswap a c]; module
    · exact hjacobi a b c
  simpa using congr($key z)

/--
*Generator reduction for the Jacobi identity on {lean}`FullCartan Y Φ`.* The bracket
{lean}`bracketBilin w rb` satisfies the Jacobi identity once {lean}`rb` is antisymmetric, each
$`\mathrm{rb}(a, b)` has weight $`w_a + w_b` under every Cartan generator, and the Jacobi identity
holds on every triple of root generators.
-/
theorem bracketBilin_jacobi (x y z : FullCartan Y Φ) :
    bracketBilin w rb x (bracketBilin w rb y z) + bracketBilin w rb y (bracketBilin w rb z x) +
      bracketBilin w rb z (bracketBilin w rb x y) = 0 := by
  let gen := Sum.elim (cartan Y Φ) (root Y Φ)
  have h₂ (u : Y ⊕ Φ) (y z : FullCartan Y Φ) :
      bracketBilin w rb (gen u) (bracketBilin w rb y z) +
        bracketBilin w rb y (bracketBilin w rb z (gen u)) +
        bracketBilin w rb z (bracketBilin w rb (gen u) y) = 0 := by
    have key : bracketBilin w rb (gen u) ∘ₗ (bracketBilin w rb).flip z +
        (bracketBilin w rb).flip (bracketBilin w rb z (gen u)) +
        bracketBilin w rb z ∘ₗ bracketBilin w rb (gen u) = 0 :=
      linearMap_ext (fun y ↦ by simpa using jacobi_gen_gen hswap hweight hjacobi u (.inl y) z)
        fun b ↦ by simpa using jacobi_gen_gen hswap hweight hjacobi u (.inr b) z
    simpa [add_rotate] using congr($key y)
  have key : (bracketBilin w rb).flip (bracketBilin w rb y z) +
      bracketBilin w rb y ∘ₗ bracketBilin w rb z +
      bracketBilin w rb z ∘ₗ (bracketBilin w rb).flip y = 0 :=
    linearMap_ext (fun x ↦ by simpa [gen] using h₂ (.inl x) y z)
      fun a ↦ by simpa [gen] using h₂ (.inr a) y z
  simpa [add_rotate] using congr($key x)

/--
The Leibniz form of the Jacobi identity for {lean}`bracketBilin w rb`, under the same
antisymmetry, weight and root-triple hypotheses as {name}`bracketBilin_jacobi`.
-/
theorem bracketBilin_leibniz (x y z : FullCartan Y Φ) :
    bracketBilin w rb x (bracketBilin w rb y z) =
      bracketBilin w rb (bracketBilin w rb x y) z +
        bracketBilin w rb y (bracketBilin w rb x z) := by
  rw [bracketBilin_skew hswap z (bracketBilin w rb x y), bracketBilin_skew hswap z x, map_neg,
    ← sub_eq_zero, ← bracketBilin_jacobi hswap hweight hjacobi x y z]; abel

end Jacobi

section BaseChange

open scoped TensorProduct

variable {M : Type*} [AddCommGroup M] (e : M ≃ₗ[ℤ] Y × (Φ →₀ ℤ)) (A : Type*) [Ring A]

open Classical in
/--
*Scalar-extension coordinates* of a {lean}`ℤ`-module {lean}`M` with full-Cartan coordinates
{lean}`e : M ≃ₗ[ℤ] Y × (Φ →₀ ℤ)`. The first factor is the scalar extension {lean}`A ⊗[ℤ] Y` of the
whole Cartan group, with no chosen splitting, and the second records one coefficient in
{lean}`A` for each root index.
-/
noncomputable def baseChangeEquiv : A ⊗[ℤ] M ≃ₗ[A] (A ⊗[ℤ] Y) × (Φ →₀ A) :=
  LinearEquiv.baseChange ℤ A _ _ e ≪≫ₗ TensorProduct.prodRight ℤ A A Y (Φ →₀ ℤ) ≪≫ₗ
    (LinearEquiv.refl A _).prodCongr (TensorProduct.finsuppScalarRight ℤ A A Φ)

/-- The Cartan coordinate of a pure tensor. -/
@[simp]
theorem baseChangeEquiv_tmul_fst (r : A) (x : M) :
    (baseChangeEquiv e A (r ⊗ₜ[ℤ] x)).1 = r ⊗ₜ[ℤ] (e x).1 := by
  simp [baseChangeEquiv]

/-- Each root coefficient of a pure tensor. -/
@[simp]
theorem baseChangeEquiv_tmul_snd_apply (r : A) (x : M) (a : Φ) :
    (baseChangeEquiv e A (r ⊗ₜ[ℤ] x)).2 a = (e x).2 a • r := by
  simp [baseChangeEquiv]

/--
The scalar extension of a Cartan embedding {lean}`f`, one with {lean}`∀ z, e (f z) = (z, 0)`,
has the given Cartan coordinate and zero root coefficients.
-/
theorem baseChangeEquiv_baseChange_of_apply_eq {f : Y →ₗ[ℤ] M} (hf : ∀ y, e (f y) = (y, 0))
    (y : A ⊗[ℤ] Y) : baseChangeEquiv e A (f.baseChange A y) = (y, 0) := by
  induction y using TensorProduct.inductionOn with
  | tmul r y => apply Prod.ext <;> simp [hf, Finsupp.ext_iff]
  | add y z hy hz => simp [hy, hz]

/--
A scalar multiple {lean}`r ⊗ₜ[ℤ] x` of a root generator {lean}`x`, one with
{lean}`e x = (0, Finsupp.single a 1)`, has the single root coefficient {lean}`r` at {lean}`a`.
-/
theorem baseChangeEquiv_tmul_of_apply_eq {x : M} {a : Φ} (hx : e x = (0, Finsupp.single a 1))
    (r : A) : baseChangeEquiv e A (r ⊗ₜ[ℤ] x) = (0, Finsupp.single a r) := by
  classical
  apply Prod.ext
  · simp [hx]
  · ext b; by_cases h : a = b <;> simp [hx, h]

/--
Reconstruction from coordinates: given a Cartan embedding {lean}`f` and root generators
{lean}`g` with the coordinates of {name}`baseChangeEquiv_baseChange_of_apply_eq` and
{name}`baseChangeEquiv_tmul_of_apply_eq`, the element with Cartan coordinate {lean}`y` and root
coefficients {lean}`c` is {lean}`f.baseChange A y + c.sum (fun a r ↦ r ⊗ₜ[ℤ] g a)`.
-/
theorem baseChangeEquiv_symm_apply {f : Y →ₗ[ℤ] M} {g : Φ → M} (hf : ∀ y, e (f y) = (y, 0))
    (hg : ∀ a, e (g a) = (0, Finsupp.single a 1)) (y : A ⊗[ℤ] Y) (c : Φ →₀ A) :
    (baseChangeEquiv e A).symm (y, c) = f.baseChange A y + c.sum (fun a r ↦ r ⊗ₜ[ℤ] g a) := by
  apply (baseChangeEquiv e A).injective
  simp only [LinearEquiv.apply_symm_apply, map_add, baseChangeEquiv_baseChange_of_apply_eq e A hf,
    map_finsuppSum, baseChangeEquiv_tmul_of_apply_eq e A (hg _)]
  apply Prod.ext
  · simp [Finsupp.sum, Prod.fst_sum]
  · simpa only [Finsupp.sum, Prod.snd_add, Prod.snd_sum, Prod.snd_zero, zero_add] using
      (Finsupp.sum_single c).symm

end BaseChange

end FullCartan

end TauCeti
