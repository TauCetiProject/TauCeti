/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid

/-!
# Tensor contraction along a scalar trace, and the operator `ψ` of a linearization

Let `f : R →+* S` be a homomorphism of commutative rings and `r : S → R` an `R`-linear map,
`S` being an `R`-module through `f`. For an `R`-module `M`, the *tensor contraction* along `r`
is the `R`-linear map `S ⊗_{R,f} M → M`, `s ⊗ m ↦ r s • m`. It is natural in `M`, so it is a
natural transformation `extendScalars f ⋙ restrictScalars f ⟶ 𝟭`. No normalization `r 1 = 1`
is assumed.

Given moreover an `S`-module `N` and an `S`-linear isomorphism `L : S ⊗_{R,f} M ≅ N`, the
*operator `ψ` of `L`* is the `R`-linear map `N → M` obtained by composing `L⁻¹` with the tensor
contraction. It is characterized by `ψ (L (s ⊗ m)) = r s • m`. When `r 1 = 1` it is a left
inverse of the semilinear map `m ↦ L (1 ⊗ m)`, it is `R`-linear (that is, `ψ (f a • n) = a • ψ n`)
but in general not `S`-linear, and it commutes with maps compatible with the linearizations.
If every `n : N` is a finite sum `∑ i, L (b i ⊗ c i n)` with fixed `b i : S`, then
`ψ n = ∑ i, r (b i) • c i n`; hence `ψ` is continuous as soon as the coordinate functions `c i`
are.

For a Frobenius `σ` of a ring `S`, a scalar left inverse `r` of `σ` (with `r (σ a * s) = a * r s`)
and a linearized Frobenius module, this is the operator `ψ` of the theory of `(φ, Γ)`-modules.

## Main definitions

* `ModuleCat.extendScalarsContraction r`: the natural tensor contraction
  `S ⊗_{R,f} M → M`, `s ⊗ m ↦ r s • m`.
* `ModuleCat.linearizationPsi r L`: the operator `ψ = contraction ∘ L⁻¹ : N → M` of an `S`-linear
  isomorphism `L : S ⊗_{R,f} M ≅ N`.

## Main results

* `ModuleCat.extendScalarsContraction_app_tmul` and
  `ModuleCat.eq_extendScalarsContraction_app_iff`: the contraction is the unique `R`-linear map
  with `s ⊗ m ↦ r s • m`.
* `ModuleCat.extendScalarsContraction_app_changeOfRings`: the contraction commutes with a change
  of rings compatible with the scalar contractions.
* `ModuleCat.linearizationPsi_hom_tmul` and `ModuleCat.eq_linearizationPsi_iff`:
  `ψ (L (s ⊗ m)) = r s • m`, and this characterizes `ψ`.
* `ModuleCat.linearizationPsi_hom_one_tmul_of_map_one`: if `r 1 = 1`, then `ψ (L (1 ⊗ m)) = m`.
* `ModuleCat.restrictScalars_map_comp_linearizationPsi`: `ψ` commutes with compatible maps.
* `ModuleCat.linearizationPsi_eq_sum` and `ModuleCat.continuous_linearizationPsi`: the
  coordinate formula for `ψ` and the resulting continuity.

## References

* K. S. Kedlaya, J. Pottharst and L. Xiao, *Cohomology of arithmetic families of
  `(φ, Γ)`-modules*, J. Amer. Math. Soc. 27 (2014), Definition 2.2.6.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §9.5.
-/

public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe v v' u₁ u₂ u₂'

namespace ModuleCat

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] {f : R →+* S}

/-- Two `R`-linear maps out of the restriction of scalars of an extension of scalars
`S ⊗_{R,f} M` agree when they agree on pure tensors. -/
@[ext]
theorem restrictScalars_extendScalars_hom_ext {M X : ModuleCat.{max v u₂} R}
    {α β : (restrictScalars f).obj ((extendScalars f).obj M) ⟶ X}
    (h : ∀ (s : S) (m : M), α (s ⊗ₜ[R,f] m) = β (s ⊗ₜ[R,f] m)) : α = β := by
  -- The restriction along `f` of the `S`-action on `S ⊗_{R,f} M` is, by definition, the action
  -- of `R` on the tensor product over `R`, so the maps are `R`-linear maps out of `S ⊗[R] M`.
  let := f.toAlgebra
  ext : 1
  exact TensorProduct.ext' h

section Contraction

variable (r : (restrictScalars f).obj (of S S) →ₗ[R] R)

/-- The *tensor contraction* along an `R`-linear map `r : S → R`: the natural `R`-linear map
`S ⊗_{R,f} M → M` sending `s ⊗ m` to `r s • m`. -/
noncomputable def extendScalarsContraction :
    extendScalars f ⋙ restrictScalars f ⟶ 𝟭 (ModuleCat.{max v u₂} R) where
  -- The restriction along `f` of the `S`-action on `S ⊗_{R,f} M` is, by definition, the action
  -- of `R` on the tensor product over `R`, so `TensorProduct.lift` supplies an `R`-linear map.
  app M := ofHom (X := (restrictScalars f).obj ((extendScalars f).obj M))
    (TensorProduct.lift ((LinearMap.lsmul R M).comp r))
  naturality _ _ g := restrictScalars_extendScalars_hom_ext fun _ m ↦
    (g.hom.map_smul _ m).symm

/-- The tensor contraction sends `s ⊗ m` to `r s • m`. -/
@[simp]
theorem extendScalarsContraction_app_tmul (M : ModuleCat.{max v u₂} R) (s : S) (m : M) :
    (Hom.hom : ((restrictScalars f).obj ((extendScalars f).obj M) ⟶ M) → _)
      ((extendScalarsContraction r).app M) (s ⊗ₜ[R,f] m) = r s • m :=
  (rfl)

/-- The tensor contraction is the unique `R`-linear map sending `s ⊗ m` to `r s • m`. -/
theorem eq_extendScalarsContraction_app_iff {M : ModuleCat.{max v u₂} R}
    (g : (restrictScalars f).obj ((extendScalars f).obj M) ⟶ M) :
    g = (extendScalarsContraction r).app M ↔ ∀ (s : S) (m : M), g (s ⊗ₜ[R,f] m) = r s • m :=
  ⟨fun h s m ↦ h ▸ extendScalarsContraction_app_tmul r M s m,
    fun h ↦ restrictScalars_extendScalars_hom_ext fun s m ↦ (h s m).trans
      (extendScalarsContraction_app_tmul r M s m).symm⟩

/-- **The tensor contraction commutes with change of rings.** Let `g : R →+* R'` and
`g' : S →+* S'` be ring maps carrying the scalar contraction `r` to `r'`, in the sense that
`r' (g' s) = g (r s)`, and let `u : M → M'` be `g`-semilinear. Then any additive map
`Φ : S ⊗_{R,f} M → S' ⊗_{R',f'} M'` with `Φ (s ⊗ m) = g' s ⊗ u m` satisfies
`contraction (Φ x) = u (contraction x)`. -/
theorem extendScalarsContraction_app_changeOfRings {R' : Type*} {S' : Type u₂'} [CommRing R']
    [CommRing S'] {f' : R' →+* S'} (r' : (restrictScalars f').obj (of S' S') →ₗ[R'] R')
    {g : R →+* R'} {g' : S →+* S'} (hr : ∀ s : S, r' (g' s) = g (r s))
    {M : ModuleCat.{max v u₂} R} {M' : ModuleCat.{max v' u₂'} R'} (u : M →ₛₗ[g] M')
    (Φ : (extendScalars f).obj M →+ (extendScalars f').obj M')
    (hΦ : ∀ (s : S) (m : M), Φ (s ⊗ₜ[R,f] m) = g' s ⊗ₜ[R',f'] u m)
    (x : (extendScalars f).obj M) :
    (extendScalarsContraction r').app M' (Φ x) = u ((extendScalarsContraction r).app M x) := by
  -- The pure tensors and sums produced by the induction live in `S ⊗[R] M` rather than in the
  -- extension of scalars, where `hΦ` and `map_add` are stated: the two carry the same `R`-module
  -- structure only up to unfolding, so these facts are chained with `trans` instead of rewritten.
  let := f.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    refine (congrArg _ (hΦ s m)).trans ((extendScalarsContraction_app_tmul r' M' _ _).trans ?_)
    exact (congrArg (· • u m) (hr s)).trans ((u.map_smulₛₗ (r s) m).symm.trans
      (congrArg u (extendScalarsContraction_app_tmul r M s m).symm))
  | add x y hx hy =>
    refine (congrArg _ (map_add Φ x y)).trans ((map_add _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) hx hy).trans ((map_add u _ _).symm.trans
      (congrArg u (map_add _ x y).symm))

end Contraction

section Psi

variable (r : (restrictScalars f).obj (of S S) →ₗ[R] R) {M : ModuleCat.{max v u₂} R}
  {N : ModuleCat.{max v u₂} S}

/-- The operator `ψ` of an `S`-linear isomorphism `L : S ⊗_{R,f} M ≅ N` along the scalar
contraction `r`: the `R`-linear map `N → M` composing `L⁻¹` with the tensor contraction, so that
`ψ (L (s ⊗ m)) = r s • m`. -/
noncomputable def linearizationPsi (L : (extendScalars f).obj M ≅ N) :
    (restrictScalars f).obj N ⟶ M :=
  (restrictScalars f).map L.inv ≫ (extendScalarsContraction r).app M

/-- `ψ` is the tensor contraction of `L⁻¹`. -/
theorem linearizationPsi_apply (L : (extendScalars f).obj M ≅ N) (n : N) :
    linearizationPsi r L n = (extendScalarsContraction r).app M (L.inv n) :=
  (rfl)

/-- `ψ (L (s ⊗ m)) = r s • m`. -/
@[simp]
theorem linearizationPsi_hom_tmul (L : (extendScalars f).obj M ≅ N) (s : S) (m : M) :
    linearizationPsi r L (L.hom (s ⊗ₜ[R,f] m)) = r s • m := by
  -- `s ⊗ₜ[R,f] m` is typed with the module `S` over itself rather than its restriction of scalars
  -- along `f`; the two structures agree only up to unfolding, so the motive of a rewrite at
  -- `L.inv (L.hom _)` would not typecheck, and the steps are chained with `trans`.
  rw [linearizationPsi_apply]
  exact (congrArg _ (L.hom_inv_id_apply _)).trans (extendScalarsContraction_app_tmul r M s m)

/-- `ψ` is the unique `R`-linear map `N → M` with `ψ (L (s ⊗ m)) = r s • m`. -/
theorem eq_linearizationPsi_iff (L : (extendScalars f).obj M ≅ N)
    (g : (restrictScalars f).obj N ⟶ M) :
    g = linearizationPsi r L ↔ ∀ (s : S) (m : M), g (L.hom (s ⊗ₜ[R,f] m)) = r s • m := by
  rw [linearizationPsi, ← Functor.mapIso_inv, Iso.eq_inv_comp,
    eq_extendScalarsContraction_app_iff]
  -- On elements, `(restrictScalars f).map L.hom ≫ g` is `g ∘ L.hom` by definition.
  exact Iff.rfl

/-- If `r 1 = 1`, then `ψ` is a left inverse of the semilinear map `m ↦ L (1 ⊗ m)`. -/
theorem linearizationPsi_hom_one_tmul_of_map_one (L : (extendScalars f).obj M ≅ N)
    (h : r (1 : S) = 1) (m : M) : linearizationPsi r L (L.hom ((1 : S) ⊗ₜ[R,f] m)) = m := by
  rw [linearizationPsi_hom_tmul, h, one_smul]

/-- `ψ` is linear over the source ring: `ψ (f a • n) = a • ψ n`. -/
@[simp]
theorem linearizationPsi_smul (L : (extendScalars f).obj M ≅ N) (a : R) (n : N) :
    linearizationPsi r L (f a • n) = a • linearizationPsi r L n :=
  -- `f a • n` is, by definition, the action of `a` on the restriction of scalars of `N`.
  (linearizationPsi r L).hom.map_smul a n

/-- **`ψ` commutes with compatible maps.** If `hM : M ⟶ M'` and `hN : N ⟶ N'` intertwine the
isomorphisms `L` and `L'`, then `hN` followed by `ψ` is `ψ` followed by `hM`. -/
@[reassoc]
theorem restrictScalars_map_comp_linearizationPsi {M' : ModuleCat.{max v u₂} R}
    {N' : ModuleCat.{max v u₂} S} (L : (extendScalars f).obj M ≅ N)
    (L' : (extendScalars f).obj M' ≅ N') (hM : M ⟶ M') (hN : N ⟶ N')
    (w : (extendScalars f).map hM ≫ L'.hom = L.hom ≫ hN) :
    (restrictScalars f).map hN ≫ linearizationPsi r L' = linearizationPsi r L ≫ hM := by
  have w' : hN ≫ L'.inv = L.inv ≫ (extendScalars f).map hM := by
    rw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]
  have h := (extendScalarsContraction r).naturality hM
  rw [Functor.comp_map, Functor.id_map] at h
  rw [linearizationPsi, linearizationPsi, ← Functor.map_comp_assoc, w', Functor.map_comp_assoc, h,
    Category.assoc]

/-- **The coordinate formula for `ψ`.** If `n = ∑ i, L (b i ⊗ c i n)`, then
`ψ n = ∑ i, r (b i) • c i n`. -/
theorem linearizationPsi_eq_sum {ι : Type*} [Fintype ι] (L : (extendScalars f).obj M ≅ N)
    (b : ι → S) (c : ι → N → M) {n : N} (hn : n = ∑ i, L.hom (b i ⊗ₜ[R,f] c i n)) :
    linearizationPsi r L n = ∑ i, r (b i) • c i n := by
  conv_lhs => rw [hn]
  refine (map_sum (linearizationPsi r L).hom _ _).trans ?_
  simp

/-- **Continuity of `ψ`.** If every `n : N` is a finite sum `∑ i, L (b i ⊗ c i n)` with fixed
`b i : S` and continuous coordinate functions `c i : N → M`, and multiplication by each scalar of
`R` is continuous on `M`, then `ψ` is continuous. -/
theorem continuous_linearizationPsi [TopologicalSpace M] [TopologicalSpace N] [ContinuousAdd M]
    [ContinuousConstSMul R M] {ι : Type*} [Fintype ι] (L : (extendScalars f).obj M ≅ N)
    (b : ι → S) (c : ι → N → M) (hc : ∀ i, Continuous (c i))
    (hn : ∀ n, n = ∑ i, L.hom (b i ⊗ₜ[R,f] c i n)) :
    Continuous fun n : N ↦ linearizationPsi r L n := by
  simp_rw [linearizationPsi_eq_sum r L b c (hn _)]
  exact continuous_finsetSum _ fun i _ ↦ (hc i).const_smul (r (b i))

end Psi

end ModuleCat
