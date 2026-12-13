/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Comap
public import TauCeti.Analysis.SpecialFunctions.Elliptic.FunctionField.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.ScalarMap
import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Topology.Codiscrete

/-!
# Scalar isogenies of complex tori on function fields

Let `L` and `L'` be period pairs with lattices `Λ` and `Λ'`, and let `c ∈ ℂ` be nonzero with
`c Λ ⊆ Λ'`. On points, multiplication by `c` induces the analytic isogeny
`PeriodPair.scalarPointHom : E_Λ(ℂ) →+ E_Λ'(ℂ)`, whose kernel has `[Λ' : c Λ]` elements
(`PeriodPair.natCard_ker_scalarPointHom`). This file constructs the same isogeny on function
fields and proves that its degree as a field extension is that index.

For `a ≠ 0` with `a Λ ⊆ Λ'` and any `b`, the affine map `z ↦ a z + b` descends to a holomorphic map
of tori `ℂ / Λ → ℂ / Λ'` (`PeriodPair.affineTorusMap`; every holomorphic map of tori is of this
form by `ContMDiff.exists_apply_mk_eq_mul_add`), and pulling back along it embeds the field of
meromorphic functions on `ℂ / Λ'` into that on `ℂ / Λ` (`PeriodPair.affineComap`). On descents of
elliptic functions it is `f ↦ f(a · + b)` (`PeriodPair.affineComap_toMeromorphicFunction`).

The translations of `ℂ / Λ` act faithfully on its meromorphic functions
(`PeriodPair.translateAlgEquiv`, `PeriodPair.translateAlgEquiv_eq_one_iff`): translation by
`p ≠ 0` moves the pole of `℘`. The translations by the classes of the `t` with `c t ∈ Λ'` form the
deck group of the covering `ℂ / Λ → ℂ / Λ'` (`PeriodPair.deckTranslations`), which has as many
elements as the kernel of the scalar map (`PeriodPair.natCard_deckTranslations`). A meromorphic
function on `ℂ / Λ` invariant under it is constant on the fibres of the covering and descends, so
the pullbacks are exactly its fixed field (`PeriodPair.fieldRange_affineComap`). By Artin's theorem
(`FixedPoints.finrank_eq_card`) the extension has degree `[Λ' : c Λ]`
(`PeriodPair.finrank_fieldRange_affineComap`).

Through the identification `PeriodPair.functionFieldEquiv` of the meromorphic functions on `ℂ / Λ`
with the function field of the Weierstrass curve `E_Λ`, the pullback along `z ↦ c z` is a
homomorphism of `ℂ`-algebras `ℂ(E_Λ') → ℂ(E_Λ)` (`PeriodPair.scalarFunctionFieldHom`), the
algebraic form of the scalar isogeny: it sends the coordinate `x` of `E_Λ'` to the elliptic
function `z ↦ ℘_Λ'(c z)` for `Λ`, a rational function of `℘_Λ` and `℘'_Λ`. Its degree is the index
`[Λ' : c Λ]`, the number of points in the kernel of the scalar map
(`PeriodPair.finrank_fieldRange_scalarFunctionFieldHom`,
`PeriodPair.finrank_fieldRange_scalarFunctionFieldHom_eq_natCard_ker`).

## Main definitions

* `PeriodPair.affineTorusMap`: the map of tori induced by `z ↦ a z + b`.
* `PeriodPair.affineComap`: the pullback of meromorphic functions along it.
* `PeriodPair.translateAlgEquiv`: translation by a point of the torus, as an automorphism of its
  field of meromorphic functions.
* `PeriodPair.deckTranslations`: the deck group of the covering induced by a scalar.
* `PeriodPair.scalarFunctionFieldHom`: the scalar isogeny on the function fields of the
  Weierstrass curves.

## Main results

* `PeriodPair.fieldRange_affineComap`: the pullbacks are the fixed field of the deck group.
* `PeriodPair.natCard_deckTranslations`: the deck group has as many elements as the kernel of the
  scalar map.
* `PeriodPair.functionFieldEquiv_scalarFunctionFieldHom_genericX`,
  `PeriodPair.functionFieldEquiv_scalarFunctionFieldHom_genericY`: the algebraic isogeny sends the
  coordinates `x`, `y` of `E_Λ'` to `℘_Λ'(c z)` and `℘'_Λ'(c z) / 2`.
* `PeriodPair.finrank_fieldRange_affineComap`,
  `PeriodPair.finrank_fieldRange_scalarFunctionFieldHom`: the degree of the pullback is the index
  `[Λ' : c Λ]`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.4 (Theorem VI.4.1: the analytic and algebraic isogenies of complex
  elliptic curves agree).
* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §8 (the pullback of meromorphic functions along a nonconstant holomorphic map).
-/

public noncomputable section

open Filter Function Set Topology TauCeti.RiemannSurface
open scoped Manifold

namespace PeriodPair

variable {L L' : PeriodPair}

/-- The orbit projection `ℂ → ℂ / L`. -/
local notation "mk" => Quotient.mk (AddAction.orbitRel L.lattice ℂ)

/-- The orbit projection `ℂ → ℂ / L'`. -/
local notation "mk'" => Quotient.mk (AddAction.orbitRel L'.lattice ℂ)

/-- The torus of `L`. -/
local notation "𝕋" L:max => AddAction.orbitRel.Quotient (PeriodPair.lattice L) ℂ

/-! ### Affine maps of complex tori -/

/-- The map of complex tori `ℂ / Λ → ℂ / Λ'` induced by the affine map `z ↦ a z + b`, for
`a Λ ⊆ Λ'`. -/
def affineTorusMap (a b : ℂ) (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) :
    𝕋 L → 𝕋 L' :=
  Quotient.lift (fun z ↦ mk' (a * z + b)) fun z w hzw ↦ by
    rw [L'.lattice.orbitRelQuotient_mk_eq_mk_iff, add_sub_add_right_eq_sub, ← mul_sub]
    exact h _ (L.lattice.orbitRel_apply_iff_sub_mem.1 hzw)

/-- The affine map of tori sends the class of `z` to the class of `a z + b`. -/
@[simp]
theorem affineTorusMap_mk (a b : ℂ) (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) (z : ℂ) :
    affineTorusMap a b h (mk z) = mk' (a * z + b) :=
  (rfl)

/-- The affine map of tori is holomorphic, since the projections `ℂ → ℂ / Λ` are local
biholomorphisms. -/
theorem mdifferentiable_affineTorusMap (a b : ℂ) (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (affineTorusMap a b h) := by
  intro x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
  refine ((L.isLocalDiffeomorph_mk z).mdifferentiableAt_comp_iff one_ne_zero).1 ?_
  exact (L'.isLocalDiffeomorph_mk.mdifferentiable one_ne_zero _).comp z
    (((differentiable_id.const_mul a).add_const b) z).mdifferentiableAt

/-- For `a ≠ 0` the affine map of tori is not constant. -/
theorem exists_affineTorusMap_ne {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) :
    ∃ x₁ x₂, affineTorusMap a b h x₁ ≠ affineTorusMap a b h x₂ := by
  refine ⟨mk (a⁻¹ * (L'.ω₁ / 2)), mk 0, ?_⟩
  rw [affineTorusMap_mk, affineTorusMap_mk, Ne, L'.lattice.orbitRelQuotient_mk_eq_mk_iff,
    mul_inv_cancel_left₀ ha, mul_zero, zero_add, add_sub_cancel_right]
  exact L'.ω₁_div_two_notMem_lattice

/-! ### Pulling back meromorphic functions -/

/-- The pullback of meromorphic functions along the map of tori `ℂ / Λ → ℂ / Λ'` induced by
`z ↦ a z + b` with `a ≠ 0` and `a Λ ⊆ Λ'`. -/
def affineComap (a : ℂˣ) (b : ℂ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) :
    MeromorphicFunction (𝕋 L') →ₐ[ℂ] MeromorphicFunction (𝕋 L) :=
  MeromorphicFunction.comap (affineTorusMap a b h) (mdifferentiable_affineTorusMap a b h)
    (exists_affineTorusMap_ne a.ne_zero b h)

/-- The pullback of `F` takes at the class of `z` the value of `F` at the class of `a z + b`. -/
@[simp]
theorem affineComap_apply_mk (a : ℂˣ) (b : ℂ) (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice)
    (F : MeromorphicFunction (𝕋 L')) (z : ℂ) :
    affineComap a b h F (mk z) = F (mk' (a * z + b)) := by
  rw [affineComap, MeromorphicFunction.comap_apply, affineTorusMap_mk]

/-- The finite part of the pullback of `F` at the class of `z` is the finite part of `F` at the
class of `a z + b`. -/
theorem finitePart_affineComap_mk (a : ℂˣ) (b : ℂ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) (F : MeromorphicFunction (𝕋 L')) (z : ℂ) :
    (affineComap a b h F).finitePart (mk z) = F.finitePart (mk' (a * z + b)) := by
  rw [affineComap, MeromorphicFunction.finitePart_comap, comp_apply, affineTorusMap_mk]

namespace IsEllipticFunction

/-- If `f` is elliptic for `L'` and `a Λ ⊆ Λ'`, then `z ↦ f (a z + b)` is elliptic for `L`. -/
protected theorem comp_mul_add {f : ℂ → ℂ} (hf : L'.IsEllipticFunction f) (a b : ℂ)
    (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) :
    L.IsEllipticFunction fun z ↦ f (a * z + b) :=
  ⟨fun z ↦ (hf.meromorphic _).comp_analyticAt (g := fun z ↦ a * z + b) (by fun_prop),
    fun l hl z ↦ by
      rw [mul_add, add_right_comm]
      exact hf.periodic _ (h l hl) _⟩

/-- If `f` is elliptic for `L'` and `a Λ ⊆ Λ'`, then `z ↦ f (a z)` is elliptic for `L`. -/
protected theorem comp_mul {f : ℂ → ℂ} (hf : L'.IsEllipticFunction f) (a : ℂ)
    (h : ∀ z ∈ L.lattice, a * z ∈ L'.lattice) : L.IsEllipticFunction fun z ↦ f (a * z) := by
  simpa using hf.comp_mul_add a 0 h

end IsEllipticFunction

/-- The pullback of the descent of an elliptic function `f` is the descent of
`z ↦ f (a z + b)`. -/
theorem affineComap_toMeromorphicFunction (a : ℂˣ) (b : ℂ)
    (h : ∀ z ∈ L.lattice, (a : ℂ) * z ∈ L'.lattice) {f : ℂ → ℂ} (hf : L'.IsEllipticFunction f) :
    affineComap a b h hf.toMeromorphicFunction = (hf.comp_mul_add a b h).toMeromorphicFunction := by
  rw [← toMeromorphicFunction_finitePart_comp_mk (affineComap a b h hf.toMeromorphicFunction)]
  refine IsEllipticFunction.toMeromorphicFunction_congr _ _ ?_
  -- `f` agrees with the finite part of its descent off a discrete set, and the homeomorphism
  -- `z ↦ a z + b` pulls this discrete set back to a discrete set
  have hf' := hf.eventuallyEq_finitePart_toMeromorphicFunction_comp_mk
  have := ((Homeomorph.mulLeft₀ (a : ℂ) a.ne_zero).trans
    (Homeomorph.addRight b)).preimage_mem_codiscreteWithin (t := univ) |>.2 hf'
  rw [preimage_univ] at this
  filter_upwards [this] with z hz
  rw [comp_apply, finitePart_affineComap_mk]
  exact hz.symm

/-! ### Translations -/

/-- Translation by the class of `t` is the affine map of tori `z ↦ z + t`. -/
private theorem add_eq_affineTorusMap (t : ℂ) :
    (· + mk t) = affineTorusMap (L := L) 1 t fun z hz ↦ by simpa using hz :=
  funext fun x ↦ Quotient.inductionOn x fun z ↦ by
    rw [affineTorusMap_mk, one_mul, L.lattice.orbitRelQuotient_mk_add]

/-- Translations of a torus are holomorphic. -/
private theorem mdifferentiable_add_const (p : 𝕋 L) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (· + p) := by
  obtain ⟨t, rfl⟩ := Quotient.mk_surjective p
  rw [add_eq_affineTorusMap]
  exact mdifferentiable_affineTorusMap _ _ _

/-- Translations of a torus are not constant. -/
private theorem exists_add_const_ne (p : 𝕋 L) : ∃ x₁ x₂ : 𝕋 L, x₁ + p ≠ x₂ + p :=
  ⟨mk (L.ω₁ / 2), 0, by
    rw [Ne, add_left_inj, ← L.lattice.orbitRelQuotient_mk_zero,
      L.lattice.orbitRelQuotient_mk_eq_mk_iff, sub_zero]
    exact L.ω₁_div_two_notMem_lattice⟩

/-- Translation by a point `p` of the torus `ℂ / Λ`, as the automorphism `F ↦ F(· + p)` of its
field of meromorphic functions. -/
def translateAlgEquiv (p : 𝕋 L) : MeromorphicFunction (𝕋 L) ≃ₐ[ℂ] MeromorphicFunction (𝕋 L) :=
  AlgEquiv.ofAlgHom
    (MeromorphicFunction.comap (· + p) (mdifferentiable_add_const p) (exists_add_const_ne p))
    (MeromorphicFunction.comap (· + -p) (mdifferentiable_add_const (-p)) (exists_add_const_ne (-p)))
    (AlgHom.ext fun F ↦ MeromorphicFunction.ext fun x ↦ by simp)
    (AlgHom.ext fun F ↦ MeromorphicFunction.ext fun x ↦ by simp)

/-- Translation by `p` sends `F` to `F(· + p)`. -/
@[simp]
theorem translateAlgEquiv_apply (p : 𝕋 L) (F : MeromorphicFunction (𝕋 L)) (x : 𝕋 L) :
    translateAlgEquiv p F x = F (x + p) := by
  simp [translateAlgEquiv]

/-- Translation by `p + q` is the composite of the translations by `p` and by `q`. -/
theorem translateAlgEquiv_add (p q : 𝕋 L) :
    translateAlgEquiv (p + q) = translateAlgEquiv p * translateAlgEquiv q :=
  AlgEquiv.ext fun F ↦ MeromorphicFunction.ext fun x ↦ by
    simp [AlgEquiv.mul_apply, add_assoc]

/-- Translation by `0` is the identity. -/
@[simp]
theorem translateAlgEquiv_zero : translateAlgEquiv (0 : 𝕋 L) = 1 :=
  AlgEquiv.ext fun F ↦ MeromorphicFunction.ext fun x ↦ by simp

/-- **Translations act faithfully**: only translation by `0` fixes every meromorphic function,
since translation by `p ≠ 0` moves the pole of `℘`. -/
@[simp]
theorem translateAlgEquiv_eq_one_iff {p : 𝕋 L} : translateAlgEquiv p = 1 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ translateAlgEquiv_zero⟩
  have h1 := congr($h L.weierstrassPMeromorphicFunction (-p))
  rw [translateAlgEquiv_apply, neg_add_cancel, AlgEquiv.one_apply] at h1
  have h2 := (L.weierstrassPMeromorphicFunction_eq_infty_iff (x := 0)).2 rfl
  rwa [h1, weierstrassPMeromorphicFunction_eq_infty_iff, neg_eq_zero] at h2

/-- Translation by distinct points gives distinct automorphisms. -/
theorem translateAlgEquiv_injective : Injective (translateAlgEquiv (L := L)) := fun p q h ↦ by
  rw [← sub_eq_zero, ← translateAlgEquiv_eq_one_iff, sub_eq_add_neg, translateAlgEquiv_add, h,
    ← translateAlgEquiv_add, add_neg_cancel, translateAlgEquiv_zero]

/-! ### The deck translations and the fixed field -/

variable (L L') in
/-- The **deck translations** of the covering `ℂ / Λ → ℂ / Λ'` induced by `z ↦ c z`: the
translations of `ℂ / Λ` by the classes of the `t` with `c t ∈ Λ'`, acting on the meromorphic
functions on `ℂ / Λ`. For `c Λ ⊆ Λ'` these are the points of the kernel of the scalar map. -/
def deckTranslations (c : ℂ) :
    Subgroup (MeromorphicFunction (𝕋 L) ≃ₐ[ℂ] MeromorphicFunction (𝕋 L)) where
  carrier := {σ | ∃ t, c * t ∈ L'.lattice ∧ translateAlgEquiv (mk t) = σ}
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s + t, by rw [mul_add]; exact add_mem hs ht, by
      rw [L.lattice.orbitRelQuotient_mk_add, translateAlgEquiv_add]⟩
  one_mem' := ⟨0, by simp, by simp⟩
  inv_mem' := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨-t, by rw [mul_neg]; exact neg_mem ht, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← translateAlgEquiv_add, ← L.lattice.orbitRelQuotient_mk_add, neg_add_cancel,
      L.lattice.orbitRelQuotient_mk_zero, translateAlgEquiv_zero]

/-- The deck translations of `c` are the translations by the classes of the `t` with
`c t ∈ Λ'`. -/
theorem mem_deckTranslations {c : ℂ}
    {σ : MeromorphicFunction (𝕋 L) ≃ₐ[ℂ] MeromorphicFunction (𝕋 L)} :
    σ ∈ deckTranslations L L' c ↔ ∃ t, c * t ∈ L'.lattice ∧ translateAlgEquiv (mk t) = σ :=
  Iff.rfl

/-- A meromorphic function `G` on `ℂ / Λ` invariant under the deck translations is the pullback
along `z ↦ c z + b` of the function `w ↦ G(c⁻¹ (w - b))` on `ℂ / Λ'`. -/
private theorem exists_affineComap_eq (c : ℂˣ) (b : ℂ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) (G : MeromorphicFunction (𝕋 L))
    (hG : ∀ σ ∈ deckTranslations L L' c, σ G = G) : ∃ F, affineComap c b h F = G := by
  let g : 𝕋 L' → OnePoint ℂ := Quotient.lift (fun w ↦ G (mk ((c : ℂ)⁻¹ * (w - b))))
    fun w w' hww' ↦ by
      have hw := L'.lattice.orbitRel_apply_iff_sub_mem.1 hww'
      have ht : (c : ℂ) * ((c : ℂ)⁻¹ * (w - w')) ∈ L'.lattice := by
        rwa [mul_inv_cancel_left₀ c.ne_zero]
      have := congr($(hG _ ⟨_, ht, rfl⟩) (mk ((c : ℂ)⁻¹ * (w' - b))))
      rw [translateAlgEquiv_apply, ← L.lattice.orbitRelQuotient_mk_add, ← mul_add,
        sub_add_sub_cancel'] at this
      exact this
  have hg (z : ℂ) : g (mk' (c * z + b)) = G (mk z) := by
    simp only [g, Quotient.lift_mk, add_sub_cancel_right, inv_mul_cancel_left₀ c.ne_zero]
  refine ⟨⟨g, fun y ↦ ?_, fun h ↦ G.coe_ne_infty (funext fun x ↦ ?_)⟩,
    MeromorphicFunction.ext fun x ↦ Quotient.inductionOn x fun z ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
    refine ((L'.isLocalDiffeomorph_mk w).mdifferentiableAt_comp_iff one_ne_zero).1 ?_
    exact (G.mdifferentiable _).comp w <|
      (L.isLocalDiffeomorph_mk.mdifferentiable one_ne_zero _).comp w
        (((differentiable_id.sub_const b).const_mul _) w).mdifferentiableAt
  · obtain ⟨z, rfl⟩ := Quotient.mk_surjective x
    rw [← hg, h]
  · rw [affineComap_apply_mk]
    exact hg z

/-- **The pullbacks along `z ↦ c z + b` are the functions invariant under the deck
translations**: the image of the pullback from `ℂ / Λ'` is the fixed field of
`PeriodPair.deckTranslations`. -/
theorem fieldRange_affineComap (c : ℂˣ) (b : ℂ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    (affineComap c b h).fieldRange = IntermediateField.fixedField (deckTranslations L L' c) := by
  ext G
  rw [AlgHom.mem_fieldRange, IntermediateField.mem_fixedField_iff]
  constructor
  · rintro ⟨F, rfl⟩ _ ⟨t, ht, rfl⟩
    refine MeromorphicFunction.ext fun x ↦ Quotient.inductionOn x fun z ↦ ?_
    rw [translateAlgEquiv_apply, ← L.lattice.orbitRelQuotient_mk_add, affineComap_apply_mk,
      affineComap_apply_mk, mul_add, add_right_comm, L'.lattice.orbitRelQuotient_mk_add _ (c * t),
      (L'.lattice.orbitRelQuotient_mk_eq_zero_iff).2 ht, add_zero]
  · exact exists_affineComap_eq c b h G

/-- **The deck group is the kernel**: there are as many deck translations as points in the kernel
of the scalar map of `E_Λ(ℂ)` induced by `c`. -/
theorem natCard_deckTranslations (c : ℂ) (h : ∀ z ∈ L.lattice, c * z ∈ L'.lattice) :
    Nat.card (deckTranslations L L' c) = Nat.card (scalarPointHom c h).ker := by
  let K := {t : ℂ // c * t ∈ L'.lattice}
  have h₁ : (deckTranslations L L' c : Set _) = Set.range fun t : K ↦ translateAlgEquiv (mk t) :=
    Set.ext fun σ ↦ ⟨fun ⟨t, ht, hσ⟩ ↦ ⟨⟨t, ht⟩, hσ⟩, fun ⟨t, hσ⟩ ↦ ⟨t, t.property, hσ⟩⟩
  have h₂ : ((scalarPointHom c h).ker : Set _) = Set.range fun t : K ↦ L.weierstrassPoint t := by
    refine Set.ext fun P ↦ ⟨fun hP ↦ ?_, fun ⟨t, hP⟩ ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
      exact ⟨⟨z, (weierstrassPoint_mem_ker_scalarPointHom_iff h z).1 hP⟩, rfl⟩
    · rw [← hP]
      exact (weierstrassPoint_mem_ker_scalarPointHom_iff h t).2 t.property
  -- both are the quotient of `K` by the relation `s - t ∈ Λ`
  refine Nat.card_congr <| (Set.equivOfEq h₁).trans <|
    (Setoid.quotientKerEquivRange _).symm.trans <| (Quotient.congrRight fun s t ↦ ?_).trans <|
      (Setoid.quotientKerEquivRange _).trans (Set.equivOfEq h₂).symm
  rw [Setoid.ker_def, Setoid.ker_def, translateAlgEquiv_injective.eq_iff,
    L.lattice.orbitRelQuotient_mk_eq_mk_iff, L.weierstrassPoint_eq_weierstrassPoint_iff]

/-! ### The degree -/

/-- **The degree of the pullback is the index.** The field of meromorphic functions on `ℂ / Λ` has
degree `[Λ' : c Λ]` over the pullbacks of the meromorphic functions on `ℂ / Λ'` along
`z ↦ c z + b`: by Artin's theorem it is the order of the group of deck translations, which acts
faithfully with this fixed field. -/
theorem finrank_fieldRange_affineComap (c : ℂˣ) (b : ℂ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    Module.finrank (affineComap c b h).fieldRange (MeromorphicFunction (𝕋 L)) =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  have hcard := natCard_deckTranslations (c : ℂ) h
  rw [natCard_ker_scalarPointHom] at hcard
  have : Finite (deckTranslations L L' c) :=
    Nat.finite_of_card_ne_zero (hcard ▸ relIndex_lattice_smul_ne_zero c h)
  have := Fintype.ofFinite (deckTranslations L L' c)
  rw [fieldRange_affineComap, ← hcard, Nat.card_eq_fintype_card]
  exact FixedPoints.finrank_eq_card _ _

/-! ### The function fields of the Weierstrass curves -/

/-- The **algebraic isogeny** of the scalar `c`, with `c ≠ 0` and `c Λ ⊆ Λ'`: the embedding of the
function field of the Weierstrass curve `E_Λ'` into that of `E_Λ` which, through
`PeriodPair.functionFieldEquiv`, is the pullback of meromorphic functions along `z ↦ c z`. -/
def scalarFunctionFieldHom (c : ℂˣ) (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    L'.weierstrassCurve.toAffine.FunctionField →ₐ[ℂ] L.weierstrassCurve.toAffine.FunctionField :=
  (L.functionFieldEquiv.symm : _ →ₐ[ℂ] _).comp
    ((affineComap c 0 h).comp (L'.functionFieldEquiv : _ →ₐ[ℂ] _))

/-- Through `PeriodPair.functionFieldEquiv`, the algebraic isogeny of `c` is the pullback along
`z ↦ c z`. -/
@[simp]
theorem functionFieldEquiv_scalarFunctionFieldHom (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice)
    (f : L'.weierstrassCurve.toAffine.FunctionField) :
    L.functionFieldEquiv (scalarFunctionFieldHom c h f) =
      affineComap c 0 h (L'.functionFieldEquiv f) := by
  simp [scalarFunctionFieldHom]

/-- The pullback along `z ↦ c z` of the descent of an elliptic function `f` is the descent of
`z ↦ f (c z)`. -/
private theorem affineComap_zero_toMeromorphicFunction (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) {f : ℂ → ℂ} (hf : L'.IsEllipticFunction f) :
    affineComap c 0 h hf.toMeromorphicFunction = (hf.comp_mul c h).toMeromorphicFunction := by
  rw [affineComap_toMeromorphicFunction]
  exact IsEllipticFunction.toMeromorphicFunction_congr _ _ (.of_forall fun z ↦ by simp)

/-- The algebraic isogeny of `c` sends the coordinate `x` of `E_Λ'` to the function
`z ↦ ℘_Λ'(c z)`, which `PeriodPair.functionFieldEquiv` identifies with a rational function on
`E_Λ`. -/
theorem functionFieldEquiv_scalarFunctionFieldHom_genericX (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    L.functionFieldEquiv (scalarFunctionFieldHom c h L'.weierstrassCurve.toAffine.genericX) =
      (L'.isEllipticFunction_weierstrassP.comp_mul c h).toMeromorphicFunction := by
  rw [functionFieldEquiv_scalarFunctionFieldHom, functionFieldEquiv_genericX,
    ← toMeromorphicFunction_weierstrassP, affineComap_zero_toMeromorphicFunction]

/-- The algebraic isogeny of `c` sends the coordinate `y` of `E_Λ'` to the function
`z ↦ ℘'_Λ'(c z) / 2`. -/
theorem functionFieldEquiv_scalarFunctionFieldHom_genericY (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    L.functionFieldEquiv (scalarFunctionFieldHom c h L'.weierstrassCurve.toAffine.genericY) =
      (L'.isEllipticFunction_derivWeierstrassP.comp_mul c h).toMeromorphicFunction / 2 := by
  rw [functionFieldEquiv_scalarFunctionFieldHom, functionFieldEquiv_genericY, map_div₀,
    map_ofNat, ← toMeromorphicFunction_derivWeierstrassP, affineComap_zero_toMeromorphicFunction]

/-- **The degree of the algebraic isogeny is the index**: the function field of `E_Λ` has degree
`[Λ' : c Λ]` over the image of the function field of `E_Λ'`. This is the number of points in the
kernel of the scalar map (`PeriodPair.natCard_ker_scalarPointHom`). -/
theorem finrank_fieldRange_scalarFunctionFieldHom (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    Module.finrank (scalarFunctionFieldHom c h).fieldRange
        L.weierstrassCurve.toAffine.FunctionField =
      (c • L).lattice.toAddSubgroup.relIndex L'.lattice.toAddSubgroup := by
  set e := L.functionFieldEquiv
  have hK : (scalarFunctionFieldHom c h).fieldRange.map (e : _ →ₐ[ℂ] _) =
      (affineComap c 0 h).fieldRange := by
    ext G
    simp only [IntermediateField.mem_map, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨_, (functionFieldEquiv_scalarFunctionFieldHom c h f).symm⟩
    · rintro ⟨F, rfl⟩
      exact ⟨_, ⟨L'.functionFieldEquiv.symm F, rfl⟩, by simp [e]⟩
  rw [← finrank_fieldRange_affineComap c 0 h]
  exact Algebra.finrank_eq_of_equiv_equiv
    ((IntermediateField.intermediateFieldMap e _).trans
      (IntermediateField.equivOfEq hK)).toRingEquiv e.toRingEquiv (RingHom.ext fun _ ↦ rfl)

/-- **The degree of the algebraic isogeny is the number of points in its kernel.** -/
theorem finrank_fieldRange_scalarFunctionFieldHom_eq_natCard_ker (c : ℂˣ)
    (h : ∀ z ∈ L.lattice, (c : ℂ) * z ∈ L'.lattice) :
    Module.finrank (scalarFunctionFieldHom c h).fieldRange
        L.weierstrassCurve.toAffine.FunctionField =
      Nat.card (scalarPointHom (c : ℂ) h).ker :=
  (finrank_fieldRange_scalarFunctionFieldHom c h).trans (natCard_ker_scalarPointHom c h).symm

end PeriodPair
