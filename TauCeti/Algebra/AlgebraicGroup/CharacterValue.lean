/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.GroupLike.Map
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Values of characters on points

Let `G = Spec H` be an affine group scheme over a commutative ring `k`, given by a Hopf algebra
`H`. A character of `G` defined over `k`, that is a homomorphism `G → 𝔾ₘ` over `k`, is a
group-like element `χ ∈ H` (`Δ χ = χ ⊗ χ`, `ε χ = 1`). Its value at a point
`x : H →ₐ[k] A` with coefficients in a commutative `k`-algebra `A` is `x χ`, a unit of `A` whose
inverse is `x (S χ)`. This file bundles the value as a group homomorphism
`χ.characterValue A : G(A) →* Aˣ` on the convolution group of points.

The value is multiplicative in the character as well as in the point, it is natural in the group
and in the coefficient algebra, and it is continuous for Tau Ceti's point topology on `G(A)` and
the topology of `Aˣ` as a unit group (the embedding `u ↦ (u, u⁻¹)` into `A × Aᵐᵒᵖ`). Continuity
needs no assumption on the topology of `A`: both `x χ` and `x (S χ)` are evaluations of `x`.

## Main declarations

* `GroupLike.characterValue`: the value `x ↦ x χ` of a character as a homomorphism to `Aˣ`.
* `GroupLike.val_characterValue`, `GroupLike.val_inv_characterValue`: its value and the value
  of its inverse.
* `GroupLike.ofConv_apply_ne_zero`: the value is not zero.
* `GroupLike.characterValue_one`, `GroupLike.characterValue_mul`,
  `GroupLike.characterValue_inv`, `GroupLike.characterValue_prod`: the value is multiplicative in
  the character.
* `GroupLike.characterValue_mapValue`: the value is natural in the coefficient algebra.
* `GroupLike.characterValue_mapDomain`: the value is natural in the group.
* `GroupLike.continuous_characterValue`: the value is continuous.
* `TauCeti.ofConv_apply_mem_range_of_forall_pow`: over a noetherian integrally closed ring, when `H`
  is spanned by its characters, a point is integral as soon as the values of every character on its
  powers have a common denominator.
* `TauCeti.PointTopology.continuous_withConv_iff_groupLike`: continuity into `G(A)` is tested on
  characters, when these span the coordinate algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, p. 16.
-/

public section

open HopfAlgebra WithConv
open scoped nonZeroDivisors

namespace GroupLike

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable (A : Type*) [CommSemiring A] [Algebra k A]

/-- The value `χ(x) = x χ ∈ Aˣ` of a character `χ` of `G = Spec H` at a point
`x : H →ₐ[k] A`, as a homomorphism from the convolution group of points to the units of `A`.
The inverse of `χ(x)` is `x (S χ)`. -/
def characterValue (χ : GroupLike k H) : WithConv (H →ₐ[k] A) →* Aˣ where
  toFun x := Units.map x.ofConv.toMonoidHom (GroupLike.toUnits k χ)
  map_one' := Units.ext <| by simp [AlgHom.convOne_apply]
  map_mul' x y := Units.ext <| by
    simp [AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]

variable {A}

/-- The value of a character `χ` at a point `x` is `x χ`. -/
@[simp]
theorem val_characterValue (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (χ.characterValue A x : A) = x.ofConv χ :=
  (rfl)

/-- The value of a character at a point is not zero. -/
theorem ofConv_apply_ne_zero [Nontrivial A] (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    x.ofConv χ ≠ 0 := by
  rw [← val_characterValue]
  exact Units.ne_zero _

/-- The inverse of the value of a character `χ` at a point `x` is `x (S χ)`. -/
@[simp]
theorem val_inv_characterValue (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    ((χ.characterValue A x)⁻¹ : Aˣ) = x.ofConv (antipode k (χ : H)) :=
  (rfl)

/-- The trivial character has value `1` at every point. -/
@[simp]
theorem characterValue_one (x : WithConv (H →ₐ[k] A)) :
    (1 : GroupLike k H).characterValue A x = 1 :=
  Units.ext <| by simp

/-- The value of a product of characters is the product of the values. -/
@[simp]
theorem characterValue_mul (χ ψ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (χ * ψ).characterValue A x = χ.characterValue A x * ψ.characterValue A x :=
  Units.ext <| by simp

/-- The value of the inverse character is the inverse of the value. -/
@[simp]
theorem characterValue_inv (χ : GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    χ⁻¹.characterValue A x = (χ.characterValue A x)⁻¹ :=
  Units.ext <| by simp

/-- The value of a power of a character is the power of the value. -/
@[simp]
theorem characterValue_zpow (χ : GroupLike k H) (n : ℤ) (x : WithConv (H →ₐ[k] A)) :
    (χ ^ n).characterValue A x = χ.characterValue A x ^ n :=
  map_zpow (MonoidHom.mk' (fun ψ : GroupLike k H ↦ ψ.characterValue A x) fun ψ ψ' ↦
    characterValue_mul ψ ψ' x) χ n

/-- The value of a finite product of characters of a commutative Hopf algebra is the product of
the values. -/
@[simp]
theorem characterValue_prod {H : Type*} [CommSemiring H] [HopfAlgebra k H] {ι : Type*}
    (s : Finset ι) (χ : ι → GroupLike k H) (x : WithConv (H →ₐ[k] A)) :
    (∏ i ∈ s, χ i).characterValue A x = ∏ i ∈ s, (χ i).characterValue A x :=
  map_prod (MonoidHom.mk' (fun ψ : GroupLike k H ↦ ψ.characterValue A x) fun ψ ψ' ↦
    characterValue_mul ψ ψ' x) χ s

/-- **Naturality in the coefficients.** Changing the coefficients of a point along an algebra
map `φ : A →ₐ[k] B` changes the value of a character by `φ`. -/
theorem characterValue_mapValue {B : Type*} [CommSemiring B] [Algebra k B] (χ : GroupLike k H)
    (φ : A →ₐ[k] B) (x : WithConv (H →ₐ[k] A)) :
    χ.characterValue B (AlgHom.mapValue φ x) = Units.map φ.toMonoidHom (χ.characterValue A x) :=
  Units.ext <| by simp

/-- **Naturality in the group.** For a homomorphism `G → G'` with coordinate map `φ : H' → H`,
the value of a character `χ'` of `G'` at the image `φ_*(x)` of a point `x` of `G` is the value
of its pullback `φ χ'` at `x`. -/
theorem characterValue_mapDomain {H' : Type*} [Semiring H'] [HopfAlgebra k H']
    (φ : H' →ₐc[k] H) (χ' : GroupLike k H') (x : WithConv (H →ₐ[k] A)) :
    χ'.characterValue A (φ.mapDomain x) = (φ.mapGroupLike χ').characterValue A x :=
  Units.ext <| by simp

open TauCeti.PointTopology in
/-- The value of a character is continuous for the point topology on the points and the
topology of the unit group `Aˣ`. No assumption on the topology of `A` is needed: the value and
its inverse are the evaluations at `χ` and `S χ`. -/
@[fun_prop]
theorem continuous_characterValue [TopologicalSpace A] (χ : GroupLike k H) :
    Continuous (χ.characterValue A) :=
  Units.continuous_iff.2 ⟨continuous_eval_ofConv (χ : H), continuous_eval_ofConv _⟩

end GroupLike

/-- **Points with bounded powers are integral.** Let `H` be a bialgebra over a noetherian integrally
closed ring `R`, spanned by its group-like elements, and `g` a point of `Spec H` over the total ring
of fractions `L` of `R`. If, for every group-like `χ`, the values `χ(gⁿ)`, `n ≥ 0`, have a common
denominator in `R`, then `g` takes values in the image of `R`. -/
theorem TauCeti.ofConv_apply_mem_range_of_forall_pow {R L H : Type*} [CommRing R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] [CommRing L] [Algebra R L] [IsFractionRing R L] [Semiring H]
    [Bialgebra R H] (hH : Submodule.span R (Set.range (GroupLike.val (R := R) (A := H))) = ⊤)
    {g : WithConv (H →ₐ[R] L)}
    (hg : ∀ χ : GroupLike R H, ∃ d ∈ R⁰, ∀ n : ℕ, d • (g ^ n).ofConv χ ∈ (algebraMap R L).range)
    (x : H) : g.ofConv x ∈ (algebraMap R L).range := by
  have hx : x ∈ Submodule.span R (Set.range (GroupLike.val (R := R))) := hH ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h =>
    -- The value of `χ` at `g` is almost integral, hence integral.
    obtain ⟨χ, rfl⟩ := h
    obtain ⟨d, hd, h⟩ := hg χ
    have hpow (n : ℕ) : (g ^ n).ofConv χ.val = g.ofConv χ.val ^ n := by
      induction n with
      | zero => simp [AlgHom.convOne_apply]
      | succ n ih =>
        simp [pow_succ, ← ih, AlgHom.convMul_apply, χ.isGroupLikeElem_val.comul_eq_tmul_self]
    have : IsAlmostIntegral R (g.ofConv χ.val) := ⟨d, hd, fun n ↦ by simpa only [hpow] using h n⟩
    exact IsIntegrallyClosed.isIntegral_iff.1 <|
      this.isIntegral_of_nonZeroDivisors_le_comap fun _ hr ↦
        (IsLocalization.map_units L ⟨_, hr⟩).mem_nonZeroDivisors
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx =>
    rw [map_smul, Algebra.smul_def]
    exact mul_mem ⟨s, rfl⟩ hx

/-- When `H` is spanned by its characters, a map into the points of `G = Spec H` is continuous
exactly when its value at each character is. -/
theorem TauCeti.PointTopology.continuous_withConv_iff_groupLike {k H A X : Type*}
    [CommSemiring k] [Semiring H] [Bialgebra k H] [Semiring A] [Algebra k A] [TopologicalSpace A]
    [IsTopologicalSemiring A] [TopologicalSpace X]
    (hH : Submodule.span k (Set.range (GroupLike.val (R := k) (A := H))) = ⊤)
    {g : X → WithConv (H →ₐ[k] A)} :
    Continuous g ↔ ∀ χ : GroupLike k H, Continuous fun x ↦ (g x).ofConv χ :=
  ((isEmbedding_eval_generators (TauCeti.Algebra.adjoin_eq_top_of_span_eq_top hH)).comp
    isHomeomorph_ofConv.isEmbedding).isInducing.continuous_iff.trans continuous_pi_iff
