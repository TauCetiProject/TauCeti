/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DecentPoint.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The algebraic `σ`-centralizer of a decent point

Let `G = Spec H` be an affine group over `E`, let `σ` be an automorphism of an `E`-algebra `L`, and
let `b ∈ G(L)`. The `σ`-centralizer `J_b` of `b` is the functor

`A ↦ {g ∈ G(A ⊗[E] L) | b σ(g) = g b}`

of `E`-algebras `A`. If `L` is finite projective over `E`, then it is represented by the affine
group `sigmaCentralizer σ b` of `TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Basic`. In the
motivating case `L` is the completed maximal unramified extension of a nonarchimedean local field
`E`, which is not finite over `E`. This file reduces that case to the finite one for a decent point
`b`.

Let `b` be decent of period `r`, with cocharacter `l` and equation `b σ(b) ⋯ σ^(r-1)(b) = l(π)`. If
`b σ(g) = g b`, then `l(π) σ^r(g) = g l(π)`. If `σ ^ r c = π ^ n c` has only the solution `c = 0`
for `n ≠ 0`, then it follows that `σ ^ r` fixes `g`, also for `g ∈ G(A ⊗[E] L)` with `A` flat over
`E`. So `g` comes from `G(A ⊗[E] K)`, where `K` is the subring of `L` fixed by `σ ^ r`. If `b` is
the image of a point of `G(K)`, then on flat algebras `J_b` is the `σ`-centralizer of this point.
For a local field, `K` is the unramified extension of degree `r`.

## Main definitions and results

All of them assume that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`, and the last two that `b`
is the image of a point of `G(K)`.

* `TauCeti.IsDecentPoint.mapValue_map_pow_eq_self_of_mem_fixedSubgroup`: `σ ^ r` fixes the points of
  the `σ`-centralizer with values in a flat `E`-algebra `A`.
* `TauCeti.IsDecentPoint.fixedSubgroupInnerTwistEquiv`: the `σ`-centralizers over `K` and over `L`
  have the same points with values in a flat `E`-algebra `A`.
* `TauCeti.IsDecentPoint.sigmaCentralizerPointsMulEquiv`: on flat `E`-algebras `A`, the
  `σ`-centralizer over `L` is represented by an affine group over `E`, if `K` is finite projective
  over `E`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §§3–4.
* M. Rapoport, Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Mathematics Studies 141
  (1996), 1.12–1.16.
-/

public section

open Algebra.TensorProduct WithConv
open scoped TensorProduct

namespace TauCeti

universe u v w t

namespace IsDecentPoint

section Points

variable {E L H : Type*} [CommRing E] [CommRing L] [Algebra E L] [Semiring H] [HopfAlgebra E H]
  {σ : L ≃ₐ[E] L} {π : Lˣ} {b : WithConv (H →ₐ[E] L)} {r : ℕ}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
  {A : Type*} [CommRing A] [Algebra E A] [Module.Flat E A]

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. For a decent point `b` of period
`r` and a flat `E`-algebra `A`, the automorphism `id ⊗ σ ^ r` of `A ⊗[E] L` fixes every point `g` of
`G(A ⊗[E] L)` with `b σ(g) = g b`. -/
theorem mapValue_map_pow_eq_self_of_mem_fixedSubgroup (h : IsDecentPoint σ π b r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    {g : WithConv (H →ₐ[E] A ⊗[E] L)}
    (hg : g ∈ fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A b)) :
    AlgHom.mapValue (map (.id E A) ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L)) g = g := by
  let := Algebra.TensorProduct.rightAlgebra (R := E) (A := A) (B := L)
  let τ : A ⊗[E] L ≃ₐ[E] A ⊗[E] L := congr 1 σ
  have hτ (x : L) : τ (algebraMap L (A ⊗[E] L) x) = algebraMap L (A ⊗[E] L) (σ x) := by
    simp [τ, Algebra.TensorProduct.right_algebraMap_apply]
  have hcongr (e : L ≃ₐ[E] L) :
      ((congr 1 e : A ⊗[E] L ≃ₐ[E] A ⊗[E] L) : A ⊗[E] L →ₐ[E] A ⊗[E] L) =
        map (.id E A) (e : L →ₐ[E] L) := by
    ext <;> simp
  have hτr : ((τ ^ r : A ⊗[E] L ≃ₐ[E] A ⊗[E] L) : A ⊗[E] L →ₐ[E] A ⊗[E] L) =
      map (.id E A) ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L) := by
    rw [congr_pow, one_pow, hcongr]
  have hincl : IsScalarTower.toAlgHom E L (A ⊗[E] L) = includeRight := by
    ext x
    rw [IsScalarTower.coe_toAlgHom', Algebra.TensorProduct.right_algebraMap_apply,
      includeRight_apply]
  have hc (n : ℤ) (hn : n ≠ 0) (c : A ⊗[E] L)
      (hc : (τ ^ r) c = ((Units.map (algebraMap L (A ⊗[E] L)) π ^ n : (A ⊗[E] L)ˣ) : _) * c) :
      c = 0 := by
    refine eq_zero_of_map_id_eq_mul A (τ := ((σ ^ r : L ≃ₐ[E] L) : L →ₐ[E] L)) (hπ n hn) ?_
    rwa [← AlgEquiv.coe_toAlgHom, hτr, ← map_zpow, Units.coe_map, MonoidHom.coe_ofClass,
      Algebra.TensorProduct.right_algebraMap_apply] at hc
  -- The image of `b` in `G(A ⊗[E] L)` is decent for `id ⊗ σ`.
  have key := (h.baseChange (B := A ⊗[E] L) (τ := τ) hτ).mapValue_pow_eq_self_of_mul_eq hc (g := g)
  rw [hτr, hincl, hcongr] at key
  exact key (AlgHom.mem_fixedSubgroup_innerTwist_iff.1 hg).symm

/-- Suppose that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`, and let `ι : K → L` be injective
with image the subring fixed by `σ ^ r`. For a decent point `b` of period `r` and a flat `E`-algebra
`A`, every point `g` of `G(A ⊗[E] L)` with `b σ(g) = g b` comes from `G(A ⊗[E] K)`. -/
theorem exists_mapValue_map_eq_of_mem_fixedSubgroup {K : Type*} [CommRing K] [Algebra E K]
    {ι : K →ₐ[E] L} (h : IsDecentPoint σ π b r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
    {g : WithConv (H →ₐ[E] A ⊗[E] L)}
    (hg : g ∈ fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A b)) :
    ∃ g₀ : WithConv (H →ₐ[E] A ⊗[E] K), AlgHom.mapValue (map (.id E A) ι) g₀ = g :=
  (AlgHom.mem_mrange_mapValue_iff_mapValue_eq
    (Module.Flat.lTensor_preserves_injective_linearMap (M := A) ι.toLinearMap hι)
    (setOf_map_id_apply_eq_self_eq_range A hr)).2
    (h.mapValue_map_pow_eq_self_of_mem_fixedSubgroup hπ hg)

section Descent

variable {K : Type*} [CommRing K] [Algebra E K] {ι : K →ₐ[E] L} {σ₀ : K →ₐ[E] K}
  {b₀ : WithConv (H →ₐ[E] K)}

variable (A) in
/-- **The `σ`-centralizer of a decent point is defined over the subring fixed by `σ ^ r`.** Suppose
that `σ ^ r c = π ^ n c` implies `c = 0` for `n ≠ 0`. Let `ι : K → L` be injective with image the
subring fixed by `σ ^ r`, let `σ₀` be the restriction of `σ` to `K`, and let `b₀ ∈ G(K)` be a point
whose image in `G(L)` is decent of period `r`. For every flat `E`-algebra `A`, the map
`G(A ⊗[E] K) → G(A ⊗[E] L)` identifies the `σ₀`-centralizer of `b₀` with the `σ`-centralizer of the
image of `b₀`. -/
noncomputable def fixedSubgroupInnerTwistEquiv
    (h : IsDecentPoint σ π (AlgHom.mapValue ι b₀) r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
    (hσ₀ : ι.comp σ₀ = (σ : L →ₐ[E] L).comp ι) :
    ↥(fixedSubgroup (σ₀.innerTwist A b₀)) ≃*
      ↥(fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A (AlgHom.mapValue ι b₀))) :=
  (AlgHom.mapValue (H := H) (map (.id E A) ι)).fixedSubgroupCongrOfInjective
    (AlgHom.mapValue_map_comp_innerTwist (.id E A) hσ₀ b₀)
    (AlgHom.mapValue_injective
      (Module.Flat.lTensor_preserves_injective_linearMap (M := A) ι.toLinearMap hι))
    fun _ hg ↦ MonoidHom.mem_range.2 (h.exists_mapValue_map_eq_of_mem_fixedSubgroup hπ hι hr hg)

/-- The identification `fixedSubgroupInnerTwistEquiv` is the map `G(A ⊗[E] K) → G(A ⊗[E] L)`. -/
@[simp]
theorem coe_fixedSubgroupInnerTwistEquiv
    (h : IsDecentPoint σ π (AlgHom.mapValue ι b₀) r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
    (hσ₀ : ι.comp σ₀ = (σ : L →ₐ[E] L).comp ι) (x : fixedSubgroup (σ₀.innerTwist A b₀)) :
    (h.fixedSubgroupInnerTwistEquiv A hπ hι hr hσ₀ x : WithConv (H →ₐ[E] A ⊗[E] L)) =
      AlgHom.mapValue (map (.id E A) ι) x := by
  rw [fixedSubgroupInnerTwistEquiv, MonoidHom.coe_fixedSubgroupCongrOfInjective_apply]

/-- The point of `G(A ⊗[E] K)` that corresponds to a point `g` of the `σ`-centralizer over `L` has
image `g` in `G(A ⊗[E] L)`. -/
theorem mapValue_map_fixedSubgroupInnerTwistEquiv_symm
    (h : IsDecentPoint σ π (AlgHom.mapValue ι b₀) r l)
    (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
    (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
    (hσ₀ : ι.comp σ₀ = (σ : L →ₐ[E] L).comp ι)
    (g : fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A (AlgHom.mapValue ι b₀))) :
    AlgHom.mapValue (map (.id E A) ι) ((h.fixedSubgroupInnerTwistEquiv A hπ hι hr hσ₀).symm g :
      WithConv (H →ₐ[E] A ⊗[E] K)) = g := by
  rw [← h.coe_fixedSubgroupInnerTwistEquiv hπ hι hr hσ₀, MulEquiv.apply_symm_apply]

end Descent

end Points

section Representability

variable {E K H : Type u} {L : Type v} [CommRing E] [CommRing K] [Algebra E K] [Module.Finite E K]
  [Module.Projective E K] [CommRing L] [Algebra E L] [CommRing H] [HopfAlgebra E H]
  {σ : L ≃ₐ[E] L} {π : Lˣ} {ι : K →ₐ[E] L} {σ₀ : K →ₐ[E] K} {b₀ : WithConv (H →ₐ[E] K)} {r : ℕ}
  {l : L ⊗[E] H →ₐc[L] LaurentPolynomial L}
  (h : IsDecentPoint σ π (AlgHom.mapValue ι b₀) r l)
  (hπ : ∀ n : ℤ, n ≠ 0 → ∀ c, (σ ^ r) c = ((π ^ n : Lˣ) : L) * c → c = 0)
  (hι : Function.Injective ι) (hr : {x | (σ ^ r) x = x} = Set.range ι)
  (hσ₀ : ι.comp σ₀ = (σ : L →ₐ[E] L).comp ι)

/-- **The `σ`-centralizer of a decent point is representable.** Suppose that `σ ^ r c = π ^ n c`
implies `c = 0` for `n ≠ 0`. Let `ι : K → L` be injective with image the subring fixed by `σ ^ r`,
let `K` be finite projective over `E`, let `σ₀` be the restriction of `σ` to `K`, and let
`b₀ ∈ G(K)` be a point whose image `b` in `G(L)` is decent of period `r`. The affine group
`sigmaCentralizer σ₀ b₀` over `E` represents the functor that sends a flat `E`-algebra `A` to the
group of all `g ∈ G(A ⊗[E] L)` with `b σ(g) = g b`. If `E` is a field, then every `A` is flat. -/
noncomputable def sigmaCentralizerPointsMulEquiv (A : Type w) [CommRing A] [Algebra E A]
    [Module.Flat E A] :
    WithConv (CommHopfAlgCat.sigmaCentralizer σ₀ b₀ →ₐ[E] A) ≃*
      ↥(fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A (AlgHom.mapValue ι b₀))) :=
  (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv σ₀ b₀ A).trans
    (h.fixedSubgroupInnerTwistEquiv A hπ hι hr hσ₀)

/-- The point of `G(A ⊗[E] L)` that corresponds to a point `x` of `sigmaCentralizer σ₀ b₀` is the
image of the point of `G(A ⊗[E] K)` that corresponds to `x`. -/
@[simp]
theorem coe_sigmaCentralizerPointsMulEquiv {A : Type w} [CommRing A] [Algebra E A]
    [Module.Flat E A] (x : WithConv (CommHopfAlgCat.sigmaCentralizer σ₀ b₀ →ₐ[E] A)) :
    (h.sigmaCentralizerPointsMulEquiv hπ hι hr hσ₀ A x : WithConv (H →ₐ[E] A ⊗[E] L)) =
      AlgHom.mapValue (map (.id E A) ι)
        (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv σ₀ b₀ A x) := by
  rw [sigmaCentralizerPointsMulEquiv, MulEquiv.trans_apply, coe_fixedSubgroupInnerTwistEquiv]

/-- The point of `sigmaCentralizer σ₀ b₀` that corresponds to a point `g` of the `σ`-centralizer
over `L` corresponds to the point of `G(A ⊗[E] K)` with image `g` in `G(A ⊗[E] L)`. -/
theorem mapValue_map_sigmaCentralizerPointsMulEquiv_symm {A : Type w} [CommRing A] [Algebra E A]
    [Module.Flat E A]
    (g : fixedSubgroup ((σ : L →ₐ[E] L).innerTwist A (AlgHom.mapValue ι b₀))) :
    AlgHom.mapValue (map (.id E A) ι) (CommHopfAlgCat.sigmaCentralizerPointsMulEquiv σ₀ b₀ A
      ((h.sigmaCentralizerPointsMulEquiv hπ hι hr hσ₀ A).symm g) :
        WithConv (H →ₐ[E] A ⊗[E] K)) = g := by
  rw [← h.coe_sigmaCentralizerPointsMulEquiv hπ hι hr hσ₀, MulEquiv.apply_symm_apply]

/-- The identification `sigmaCentralizerPointsMulEquiv` is natural in the flat `E`-algebra `A`. -/
theorem mapValue_sigmaCentralizerPointsMulEquiv {A : Type w} {B : Type t} [CommRing A] [Algebra E A]
    [Module.Flat E A] [CommRing B] [Algebra E B] [Module.Flat E B] (φ : A →ₐ[E] B)
    (x : WithConv (CommHopfAlgCat.sigmaCentralizer σ₀ b₀ →ₐ[E] A)) :
    AlgHom.mapValue (map φ (.id E L))
        (h.sigmaCentralizerPointsMulEquiv hπ hι hr hσ₀ A x : WithConv (H →ₐ[E] A ⊗[E] L)) =
      h.sigmaCentralizerPointsMulEquiv hπ hι hr hσ₀ B (AlgHom.mapValue φ x) := by
  rw [coe_sigmaCentralizerPointsMulEquiv, coe_sigmaCentralizerPointsMulEquiv,
    ← CommHopfAlgCat.mapValue_sigmaCentralizerPointsMulEquiv, AlgHom.mapValue_mapValue,
    AlgHom.mapValue_mapValue, ← map_comp, ← map_comp]
  simp only [AlgHom.comp_id, AlgHom.id_comp]

end Representability

end IsDecentPoint

end TauCeti
