/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.Points
public import Mathlib.Algebra.Lie.BaseChange
import TauCeti.Algebra.Lie.Chevalley.RankTwo
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.ChevalleyRelations
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Commutator.G2.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Commutator.G2.ShortPair
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.MultiplyLacedRelations
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.RootRelations

/-!
# The Chevalley commutator formula for a root pairing with a table

Let `P` be a finite integral root pairing with a table `c` of Chevalley constants, with entries
`N i j`, and let `y` be a family of cocharacters indexed by a finite type. The root vectors
`1 ⊗ eᵢ` and the Cartan vectors `1 ⊗ H_{y j}` of the rational Chevalley Lie algebra, a
representation `ρ`, a stable lattice `M` with a basis and a family of weights give a toral Kostant
closure over `ℤ`, with a root subgroup `x i` for every root `i`.

This file proves the commutator formula of Chevalley

```text
⁅x_α(t), x_β(u)⁆ = x_α(t) x_β(u) x_α(t)⁻¹ x_β(u)⁻¹ = ∏ x_{pα+qβ}(C t^p u^q)
```

for all roots `α` and `β` with `α + β ≠ 0`. There is one formula for each case of
`RootPairing.IsRootSumCase`, exactly one of which holds by
`RootPairing.existsUnique_isRootSumCase`. Every integer `C` is given by entries of the table, and
the divisions by `2` and by `3` are exact divisions in `ℤ`; so the formulas hold over every
commutative ring, in particular in the characteristics `2` and `3`. No condition on the
representation or on the weights is necessary, except that the root vectors act nilpotently.

With `γ = α + β` the formulas are, in the order of the factors:

* `γ` is no root: the two elements commute;
* `α + γ` and `β + γ` are no roots: `x_γ(N α β t u)`;
* `δ = α + γ` is a root, `β + γ` and `α + δ` are none:
  `x_γ(N α β t u) x_δ(N α β (N α γ / 2) t² u)`;
* `δ = β + γ` is a root, `α + γ` and `β + δ` are none:
  `x_γ(N α β t u) x_δ(N α β (N β γ / 2) t u²)`;
* `δ = α + γ` and `ε = γ + β` are roots (two short roots of type `G₂`):
  `x_ε(-(N α β / 2) (N γ β) t u²) x_δ((N α β / 2) (N α γ) t² u) x_γ(N α β t u)`;
* `δ = α + γ` and `ε = α + δ` are roots, with `ζ = δ + γ` (type `G₂`, `α` short, `β` long):
  `x_ζ(-d (N α β) (N δ γ / 3) t³ u²) x_ε(d (N α δ / 3) t³ u) x_δ(d t² u) x_γ(N α β t u)` with
  `d = N α β (N α γ / 2)`;
* `δ = β + γ` and `ε = β + δ` are roots, with `ζ = δ + γ` (type `G₂`, `α` long, `β` short):
  `x_γ(N α β t u) x_δ(d t u²) x_ε(d (N β δ / 3) t u³) x_ζ(d (N α β) (N δ γ / 3) t² u³)` with
  `d = N α β (N β γ / 2)`.

## Main results

The formulas for the morphisms from the additive group, on scheme-valued points, are
`commute_kostantRootSubgroupToToral_of_notMem` and
`commutatorElement_kostantRootSubgroupToToral_of_…`. The formulas for the matrix-valued points over
a commutative ring in any universe are `commute_kostantToralRootSubgroupPoints_of_notMem` and
`commutatorElement_kostantToralRootSubgroupPoints_of_…`. The endings are `no_double`,
`double_chain`, `reverse_double_chain`, `g2_short_pair`, `triple_chain` and `reverse_triple_chain`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* R. W. Carter, *Simple Groups of Lie Type*, Theorem 5.2.2. The convention here is
  `⁅x, y⁆ = x y x⁻¹ y⁻¹`, not Carter's `x⁻¹ y⁻¹ x y`.
-/

public section

open AlgebraicGeometry CategoryTheory Set
open TauCeti TauCeti.UniversalEnvelopingAlgebra
open Multiplicative (ofAdd)
open scoped CategoryTheory.MonObj commutatorElement TensorProduct

/-! ### Commutators from product relations -/

section Group

variable {G A : Type*} [Group G] [CommRing A]

/-- A product relation at `y⁻¹` gives the commutator of `x` and `y`. -/
private theorem commutatorElement_eq_inv_of_mul_inv_eq {x y z : G} (h : x * y⁻¹ = y⁻¹ * z * x) :
    ⁅x, y⁆ = z⁻¹ := by
  have hz : z = y * (x * y⁻¹) * x⁻¹ := by rw [h]; group
  rw [hz, commutatorElement_def]
  group

/-- The commutator of the product relation for two short roots of type `G₂`. -/
private theorem commutatorElement_eq_of_short_pair (x y z v w : Multiplicative A →* G)
    {c d a c' d' a' : ℤ} (hc : 2 * c = c') (hd : 3 * d = d') (ha : 3 * a = a')
    (h : ∀ t u : A, x (ofAdd t) * y (ofAdd u) = y (ofAdd u) * z (ofAdd ((c : A) * (2 * t * u))) *
      v (ofAdd ((d : A) * (3 * t ^ 2 * u))) * w (ofAdd ((a : A) * (3 * t * u ^ 2))) *
      x (ofAdd t)) (t u : A) :
    ⁅x (ofAdd t), y (ofAdd u)⁆ = w (ofAdd (((-a' : ℤ) : A) * (t * u ^ 2))) *
      v (ofAdd ((d' : A) * (t ^ 2 * u))) * z (ofAdd ((c' : A) * (t * u))) := by
  have h' := h t (-u)
  rw [ofAdd_neg, map_inv, mul_assoc (y _)⁻¹, mul_assoc (y _)⁻¹] at h'
  rw [commutatorElement_eq_inv_of_mul_inv_eq h', ← hc, ← hd, ← ha]
  simp only [mul_inv_rev, ← MonoidHom.map_inv, ← ofAdd_neg, ← mul_assoc]
  push_cast
  ring_nf

/-- The commutator of the product relation for a short and a long root of type `G₂`. -/
private theorem commutatorElement_eq_of_triple (x y z v w o : Multiplicative A →* G)
    {c d a b : ℤ}
    (h : ∀ t u : A, x (ofAdd t) * y (ofAdd u) = y (ofAdd u) * z (ofAdd ((c : A) * (t * u))) *
      v (ofAdd ((d : A) * (t ^ 2 * u))) * w (ofAdd ((a : A) * (t ^ 3 * u))) *
      o (ofAdd ((b : A) * (t ^ 3 * u ^ 2))) * x (ofAdd t)) (t u : A) :
    ⁅x (ofAdd t), y (ofAdd u)⁆ = o (ofAdd (((-b : ℤ) : A) * (t ^ 3 * u ^ 2))) *
      w (ofAdd ((a : A) * (t ^ 3 * u))) * v (ofAdd ((d : A) * (t ^ 2 * u))) *
      z (ofAdd ((c : A) * (t * u))) := by
  have h' := h t (-u)
  rw [ofAdd_neg, map_inv, mul_assoc (y _)⁻¹, mul_assoc (y _)⁻¹, mul_assoc (y _)⁻¹] at h'
  rw [commutatorElement_eq_inv_of_mul_inv_eq h']
  simp only [mul_inv_rev, ← MonoidHom.map_inv, ← ofAdd_neg, ← mul_assoc]
  push_cast
  ring_nf

/-- The commutator of `commutatorElement_eq_of_triple` with the long root first. -/
private theorem commutatorElement_eq_of_reverse_triple (x y z v w o : Multiplicative A →* G)
    {c d a b c' d' a' b' : ℤ}
    (h : ∀ t u : A, x (ofAdd t) * y (ofAdd u) = y (ofAdd u) * z (ofAdd ((c : A) * (t * u))) *
      v (ofAdd ((d : A) * (t ^ 2 * u))) * w (ofAdd ((a : A) * (t ^ 3 * u))) *
      o (ofAdd ((b : A) * (t ^ 3 * u ^ 2))) * x (ofAdd t))
    (hc : -c = c') (hd : -d = d') (ha : -a = a') (hb : b = b') (t u : A) :
    ⁅y (ofAdd t), x (ofAdd u)⁆ = z (ofAdd ((c' : A) * (t * u))) *
      v (ofAdd ((d' : A) * (t * u ^ 2))) * w (ofAdd ((a' : A) * (t * u ^ 3))) *
      o (ofAdd ((b' : A) * (t ^ 2 * u ^ 3))) := by
  rw [← commutatorElement_inv, commutatorElement_eq_of_triple x y z v w o h, ← hc, ← hd, ← ha,
    ← hb]
  simp only [mul_inv_rev, ← MonoidHom.map_inv, ← ofAdd_neg, ← mul_assoc]
  push_cast
  ring_nf

end Group

namespace RootPairing.ChevalleyLieAlgebra

variable {I X Y : Type*} {J : Type} [AddCommGroup X] [AddCommGroup Y] [Finite I]
  {P : RootPairing I ℤ X Y} (c : P.ChevalleyConstants) (y : J → Y)

local notation "E" => (fun i : I ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i)
local notation "H" => (fun j : J ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j))
local notation "N" => c.structConst

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  (ρ : _root_.UniversalEnvelopingAlgebra ℚ (ℚ ⊗[ℤ] ChevalleyLieAlgebra c) →ₐ[ℚ] Module.End ℚ V)
  (M : AddSubgroup V)
  (hM : ∀ a ∈ kostantForm (fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] root c i) (fun j ↦ (1 : ℚ) ⊗ₜ[ℤ] cartan c (y j)),
    ∀ v ∈ M, ρ a v ∈ M)
  (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((1 : ℚ) ⊗ₜ[ℤ] root c i))))
  {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (wt : Fin n → J → ℤ) {α β γ δ ε ζ : I}

/-! ### The formulas for the root-subgroup morphisms -/

section Morphisms

variable [Finite J] (A : Type) [CommRing A] (t u : A)

-- The value of the root subgroup of `i` at the point of the additive group with parameter `s`.
local notation "x[" i "](" s ")" =>
  CategoryStruct.comp (MulEquiv.symm (AdditiveGroup.schemePointsMulEquiv A) (ofAdd s))
    (Mon.Hom.hom (InducedCategory.Hom.hom (kostantRootSubgroupToToral E H ρ M hM hnil b wt i)))

/-- The root subgroup of `i` on the scheme-valued points, with its parameter in the ring. -/
private noncomputable def schemeParam (i : I) : Multiplicative A →*
    ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (kostantToralGroupScheme E H ρ M hM hnil b wt).X) :=
  (IsMonHom.monoidHom (kostantRootSubgroupToToral E H ρ M hM hnil b wt i).hom.hom _).comp
    (AdditiveGroup.schemePointsMulEquiv A).symm.toMonoidHom

/-- **The commutator formula when `α + β` is neither a root nor zero**: the root subgroups of `α`
and `β` commute. -/
theorem commute_kostantRootSubgroupToToral_of_notMem (hαβ : P.root α + P.root β ∉ range P.root)
    (hne : P.root α + P.root β ≠ 0) : Commute x[α](t) x[β](u) :=
  commute_kostantRootSubgroupToToral E H ρ M hM b hnil wt A
    (tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hαβ hne) _ _

/-- **The commutator formula when only `γ = α + β` is a root**: the commutator has the one factor
`x_γ(N α β t u)`. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_no_double
    (hγ : P.root γ = P.root α + P.root β) (hα : P.root α + P.root γ ∉ range P.root)
    (hβ : P.root β + P.root γ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ = x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hβγ⟩ := tmul_root_lie_of_no_double (K := ℚ) c hγ hα hβ
  exact commutatorElement_kostantRootSubgroupToToral_of_lie_eq E H ρ M hM b hnil wt A
    hαβ hαγ hβγ _ _ _ (by simp)

/-- **The commutator formula along a double chain** `β`, `γ = α + β`, `δ = α + γ`, when `β + γ` and
`α + δ` are no roots. The factor at `δ = 2α + β` has a parameter of degree two in `t`. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_double_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hβ : P.root β + P.root γ ∉ range P.root) (hα : P.root α + P.root δ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N α γ / 2) : ℤ) : A) * (t ^ 2 * u)) := by
  obtain ⟨hαβ, hααβ, hαδ, hβγ⟩ := tmul_root_lie_of_double_chain (K := ℚ) c hγ hδ hβ hα
  exact commutatorElement_kostantRootSubgroupToToral_of_lie_lie_eq E H ρ M hM b hnil wt A
    hαβ hααβ hαδ hβγ _ _ _ _ (by simp) (by simp)

/-- **The commutator formula along a double chain** `α`, `γ = α + β`, `δ = β + γ`, when `α + γ` and
`β + δ` are no roots. The factor at `δ = α + 2β` has a parameter of degree two in `u`. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_reverse_double_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root β + P.root γ)
    (hα : P.root α + P.root γ ∉ range P.root) (hβ : P.root β + P.root δ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N β γ / 2) : ℤ) : A) * (t * u ^ 2)) := by
  obtain ⟨-, hββα, hβδ, hαγ⟩ :=
    tmul_root_lie_of_double_chain (K := ℚ) c (hγ.trans (add_comm _ _)) hδ hα hβ
  exact commutatorElement_kostantRootSubgroupToToral_of_lie_lie_rev_eq E H ρ M hM b hnil wt A
    (tmul_root_lie_tmul_root_of_root_eq_add c hγ) hββα hβδ hαγ _ _ _ _ (by simp)
    (by simp [c.structConst_swap α β])

/-- **The commutator formula of two short roots of type `G₂`**: the vectors `γ = α + β`,
`δ = 2α + β` and `ε = α + 2β` are roots. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    ⁅x[α](t), x[β](u)⁆ =
      x[ε](((-(N α β / 2 * N γ β) : ℤ) : A) * (t * u ^ 2)) *
        x[δ](((N α β / 2 * N α γ : ℤ) : A) * (t ^ 2 * u)) * x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hγβ, hαδ, hαε, hβε⟩ := tmul_root_lie_of_g2_short_pair (K := ℚ) c hγ hδ hε
  obtain ⟨h₂, h₃, h₃'⟩ := c.mul_structConst_ediv_of_g2_short_pair hγ hδ hε
  exact commutatorElement_eq_of_short_pair
    (schemeParam c y ρ M hM hnil b wt A α) (schemeParam c y ρ M hM hnil b wt A β)
    (schemeParam c y ρ M hM hnil b wt A γ) (schemeParam c y ρ M hM hnil b wt A δ)
    (schemeParam c y ρ M hM hnil b wt A ε)
    h₂ (by rw [mul_left_comm, h₃]) (by rw [mul_left_comm, h₃'])
    (fun t u ↦ kostantRootSubgroupToToral_mul_of_g2_short_pair E H ρ M hM b hnil wt A
      hαβ hαγ hγβ hαδ hαε hβε _ _ _ _ _ (by simp) (by simp) (by simp)) t u

/-- **The commutator formula along a triple chain** `β`, `α + β`, `2α + β`, `3α + β`. This is
type `G₂` with `α` short and `β` long, and `ζ = 3α + 2β` is also a root. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) :
    ⁅x[α](t), x[β](u)⁆ =
      x[ζ](((-(N α β * (N α γ / 2) * N α β * (N δ γ / 3)) : ℤ) : A) * (t ^ 3 * u ^ 2)) *
        x[ε](((N α β * (N α γ / 2) * (N α δ / 3) : ℤ) : A) * (t ^ 3 * u)) *
        x[δ](((N α β * (N α γ / 2) : ℤ) : A) * (t ^ 2 * u)) * x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hαδ, hδγ, hαε, hβγ⟩ := tmul_root_lie_of_triple_chain (K := ℚ) c hγ hδ hε hζ
  exact commutatorElement_eq_of_triple
    (schemeParam c y ρ M hM hnil b wt A α) (schemeParam c y ρ M hM hnil b wt A β)
    (schemeParam c y ρ M hM hnil b wt A γ) (schemeParam c y ρ M hM hnil b wt A δ)
    (schemeParam c y ρ M hM hnil b wt A ε) (schemeParam c y ρ M hM hnil b wt A ζ)
    (fun t u ↦ kostantRootSubgroupToToral_mul_of_lie_eq_three_nsmul E H ρ M hM b hnil wt A
      hαβ hαγ hαδ hδγ hαε hβγ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)) t u

/-- **The commutator formula along a triple chain** `α`, `α + β`, `α + 2β`, `α + 3β`. This is
type `G₂` with `α` long and `β` short, and `ζ = 2α + 3β` is also a root. -/
theorem commutatorElement_kostantRootSubgroupToToral_of_reverse_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root β + P.root γ)
    (hε : P.root ε = P.root β + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N β γ / 2) : ℤ) : A) * (t * u ^ 2)) *
        x[ε](((N α β * (N β γ / 2) * (N β δ / 3) : ℤ) : A) * (t * u ^ 3)) *
        x[ζ](((N α β * (N β γ / 2) * N α β * (N δ γ / 3) : ℤ) : A) * (t ^ 2 * u ^ 3)) := by
  obtain ⟨hβα, hβγ, hβδ, hδγ, hβε, hαγ⟩ :=
    tmul_root_lie_of_triple_chain (K := ℚ) c (hγ.trans (add_comm _ _)) hδ hε hζ
  exact commutatorElement_eq_of_reverse_triple (c := N β α) (d := N β α * (N β γ / 2))
    (a := N β α * (N β γ / 2) * (N β δ / 3)) (b := N β α * (N β γ / 2) * N β α * (N δ γ / 3))
    (schemeParam c y ρ M hM hnil b wt A β) (schemeParam c y ρ M hM hnil b wt A α)
    (schemeParam c y ρ M hM hnil b wt A γ) (schemeParam c y ρ M hM hnil b wt A δ)
    (schemeParam c y ρ M hM hnil b wt A ε) (schemeParam c y ρ M hM hnil b wt A ζ)
    (fun t u ↦ kostantRootSubgroupToToral_mul_of_lie_eq_three_nsmul E H ρ M hM b hnil wt A
      hβα hβγ hβδ hδγ hβε hαγ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp))
    (by simp [c.structConst_swap α β]) (by simp [c.structConst_swap α β])
    (by simp [c.structConst_swap α β]) (by simp [c.structConst_swap α β]) t u

end Morphisms

/-! ### The formulas on the points over a commutative ring -/

section Points

variable [Fintype J] (A : Type*) [CommRing A] (t u : A)

-- The value of the root subgroup of `i` at the parameter `s`.
local notation "x[" i "](" s ")" =>
  kostantToralRootSubgroupPoints E H ρ M hM hnil b wt i A (ofAdd s)

/-- **The commutator formula when `α + β` is neither a root nor zero**, on points: the root
subgroups of `α` and `β` commute. -/
theorem commute_kostantToralRootSubgroupPoints_of_notMem
    (hαβ : P.root α + P.root β ∉ range P.root) (hne : P.root α + P.root β ≠ 0) :
    Commute x[α](t) x[β](u) := by
  refine Subtype.ext ?_
  simpa using (commute_kostantRootSubgroupMatrix E H ρ M hM b
    (tmul_root_lie_tmul_root_of_notMem_of_add_ne_zero c hαβ hne) (hnil α) (hnil β)
    (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
    (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u))).eq

/-- **The commutator formula when only `γ = α + β` is a root**: the commutator has the one factor
`x_γ(N α β t u)`, on points. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_no_double
    (hγ : P.root γ = P.root α + P.root β) (hα : P.root α + P.root γ ∉ range P.root)
    (hβ : P.root β + P.root γ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ = x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hβγ⟩ := tmul_root_lie_of_no_double (K := ℚ) c hγ hα hβ
  refine Subtype.ext ?_
  simpa [commutatorElement_def] using
    commutatorElement_kostantRootSubgroupMatrix_of_lie_eq' E H ρ M hM b hαβ hαγ hβγ
      (hnil α) (hnil β) (hnil γ) (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
      (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u))

/-- **The commutator formula along a double chain** `β`, `γ = α + β`, `δ = α + γ`, when `β + γ` and
`α + δ` are no roots, on points. The factor at `δ = 2α + β` has a parameter of degree two in `t`. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_double_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hβ : P.root β + P.root γ ∉ range P.root) (hα : P.root α + P.root δ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N α γ / 2) : ℤ) : A) * (t ^ 2 * u)) := by
  obtain ⟨hαβ, hααβ, hαδ, hβγ⟩ := tmul_root_lie_of_double_chain (K := ℚ) c hγ hδ hβ hα
  refine Subtype.ext ?_
  simpa [commutatorElement_def] using
    commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_eq' E H ρ M hM b hαβ hααβ hαδ hβγ
      (hnil α) (hnil β) (hnil γ) (hnil δ) (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
      (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u))

/-- **The commutator formula along a double chain** `α`, `γ = α + β`, `δ = β + γ`, when `α + γ` and
`β + δ` are no roots, on points. The factor at `δ = α + 2β` has a parameter of degree two in `u`. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_reverse_double_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root β + P.root γ)
    (hα : P.root α + P.root γ ∉ range P.root) (hβ : P.root β + P.root δ ∉ range P.root) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N β γ / 2) : ℤ) : A) * (t * u ^ 2)) := by
  obtain ⟨-, hββα, hβδ, hαγ⟩ :=
    tmul_root_lie_of_double_chain (K := ℚ) c (hγ.trans (add_comm _ _)) hδ hα hβ
  refine Subtype.ext ?_
  simpa [commutatorElement_def, c.structConst_swap α β] using
    commutatorElement_kostantRootSubgroupMatrix_of_lie_lie_rev_eq' E H ρ M hM b
      (tmul_root_lie_tmul_root_of_root_eq_add c hγ) hββα hβδ hαγ
      (hnil α) (hnil β) (hnil γ) (hnil δ) (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
      (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u))

/-- **The commutator formula of two short roots of type `G₂`**, on points: the vectors `γ = α + β`,
`δ = 2α + β` and `ε = α + 2β` are roots. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_g2_short_pair
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root γ + P.root β) :
    ⁅x[α](t), x[β](u)⁆ =
      x[ε](((-(N α β / 2 * N γ β) : ℤ) : A) * (t * u ^ 2)) *
        x[δ](((N α β / 2 * N α γ : ℤ) : A) * (t ^ 2 * u)) * x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hγβ, hαδ, hαε, hβε⟩ := tmul_root_lie_of_g2_short_pair (K := ℚ) c hγ hδ hε
  obtain ⟨h₂, h₃, h₃'⟩ := c.mul_structConst_ediv_of_g2_short_pair hγ hδ hε
  exact commutatorElement_eq_of_short_pair
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt α A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt β A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt γ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt δ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt ε A)
    h₂ (by rw [mul_left_comm, h₃]) (by rw [mul_left_comm, h₃'])
    (fun t u ↦ Subtype.ext <| by
      simpa [kostantRootSubgroupMatrix_def] using congrArg
        (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom)
        (kostantRootSubgroupPoints_mul_of_g2_short_pair' E H ρ M hM hαβ hαγ hγβ hαδ hαε hβε
          (hnil _) (hnil _) (hnil _) (hnil _) (hnil _)
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u)))) t u

/-- **The commutator formula along a triple chain** `β`, `α + β`, `2α + β`, `3α + β`, on points.
This is type `G₂` with `α` short and `β` long, and `ζ = 3α + 2β` is also a root. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root α + P.root γ)
    (hε : P.root ε = P.root α + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) :
    ⁅x[α](t), x[β](u)⁆ =
      x[ζ](((-(N α β * (N α γ / 2) * N α β * (N δ γ / 3)) : ℤ) : A) * (t ^ 3 * u ^ 2)) *
        x[ε](((N α β * (N α γ / 2) * (N α δ / 3) : ℤ) : A) * (t ^ 3 * u)) *
        x[δ](((N α β * (N α γ / 2) : ℤ) : A) * (t ^ 2 * u)) * x[γ]((N α β : A) * (t * u)) := by
  obtain ⟨hαβ, hαγ, hαδ, hδγ, hαε, hβγ⟩ := tmul_root_lie_of_triple_chain (K := ℚ) c hγ hδ hε hζ
  exact commutatorElement_eq_of_triple
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt α A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt β A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt γ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt δ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt ε A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt ζ A)
    (fun t u ↦ Subtype.ext <| by
      simpa [kostantRootSubgroupMatrix_def] using congrArg
        (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom)
        (kostantRootSubgroupPoints_mul_of_lie_eq_three_nsmul' E H ρ M hM hαβ hαγ hαδ hδγ hαε hβγ
          (hnil _) (hnil _) (hnil _) (hnil _) (hnil _) (hnil _)
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u)))) t u

/-- **The commutator formula along a triple chain** `α`, `α + β`, `α + 2β`, `α + 3β`, on points.
This is type `G₂` with `α` long and `β` short, and `ζ = 2α + 3β` is also a root. -/
theorem commutatorElement_kostantToralRootSubgroupPoints_of_reverse_triple_chain
    (hγ : P.root γ = P.root α + P.root β) (hδ : P.root δ = P.root β + P.root γ)
    (hε : P.root ε = P.root β + P.root δ) (hζ : P.root ζ = P.root δ + P.root γ) :
    ⁅x[α](t), x[β](u)⁆ =
      x[γ]((N α β : A) * (t * u)) * x[δ](((N α β * (N β γ / 2) : ℤ) : A) * (t * u ^ 2)) *
        x[ε](((N α β * (N β γ / 2) * (N β δ / 3) : ℤ) : A) * (t * u ^ 3)) *
        x[ζ](((N α β * (N β γ / 2) * N α β * (N δ γ / 3) : ℤ) : A) * (t ^ 2 * u ^ 3)) := by
  obtain ⟨hβα, hβγ, hβδ, hδγ, hβε, hαγ⟩ :=
    tmul_root_lie_of_triple_chain (K := ℚ) c (hγ.trans (add_comm _ _)) hδ hε hζ
  exact commutatorElement_eq_of_reverse_triple (c := N β α) (d := N β α * (N β γ / 2))
    (a := N β α * (N β γ / 2) * (N β δ / 3)) (b := N β α * (N β γ / 2) * N β α * (N δ γ / 3))
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt β A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt α A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt γ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt δ A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt ε A)
    (kostantToralRootSubgroupPoints E H ρ M hM hnil b wt ζ A)
    (fun t u ↦ Subtype.ext <| by
      simpa [kostantRootSubgroupMatrix_def] using congrArg
        (Units.map (LinearMap.toMatrixAlgEquiv (b.baseChange A)).toMonoidHom)
        (kostantRootSubgroupPoints_mul_of_lie_eq_three_nsmul' E H ρ M hM hβα hβγ hβδ hδγ hβε hαγ
          (hnil _) (hnil _) (hnil _) (hnil _) (hnil _) (hnil _)
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd t))
          (AdditiveGroup.gaPointsMulEquiv.symm (ofAdd u))))
    (by simp [c.structConst_swap α β]) (by simp [c.structConst_swap α β])
    (by simp [c.structConst_swap α β]) (by simp [c.structConst_swap α β]) t u

end Points

end RootPairing.ChevalleyLieAlgebra
