/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Cochain
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Hom

/-!
# Functoriality of the Chevalley–Eilenberg complex

A Lie algebra morphism `φ : L' →ₗ⁅R⁆ L` and a linear map of coefficient modules `e : M →ₗ[R] M'`
act on Chevalley–Eilenberg `n`-cochains by pulling arguments back along `φ` and pushing values
forward along `e` (`TauCeti.LieModule.Cohomology.cochainMap`). In degrees one and two, this agrees
with pre- and post-composition of linear maps and with `LieModule.Cohomology.twoCochainMap`.

When `e` intertwines the actions along `φ`, in the sense that `e ⁅φ x, m⁆ = ⁅x, e m⁆` for all
`x : L'` and `m : M` (for instance when both modules carry the trivial action, or when `φ` is the
identity and `e` is a morphism of `L`-modules), `cochainMap` intertwines the Lie derivatives
(`cochainMap_lie`) and therefore commutes with the Chevalley–Eilenberg differential in every degree
(`cochainMap_d`) by induction through Cartan's formula. Within fixed Lie algebra and coefficient
universes, the
degreewise maps assemble into a chain map on `cochainComplex` (`cochainComplexMap`) and induce
functorial maps on Lie algebra cohomology (`cohomologyMap`), contravariant in the Lie algebra and
covariant in the coefficients.

## Main definitions

* `TauCeti.LieModule.Cohomology.cochainMap`: pullback along `φ : L' →ₗ⁅R⁆ L` and coefficient
  pushforward along `e : M →ₗ[R] M'` on `n`-cochains.
* `TauCeti.LieModule.Cohomology.cochainEquiv`: the linear equivalence on `n`-cochains induced by
  a Lie equivalence and a linear equivalence of coefficients.
* `TauCeti.LieModule.Cohomology.cochainComplexMap`: the induced chain map on Chevalley–Eilenberg
  cochain complexes for equivariant `(e, φ)`.
* `TauCeti.LieModule.Cohomology.cohomologyMap`: the induced morphism on degree-`n` cohomology.
* `TauCeti.LieModule.Cohomology.cochainComplexIso`, `TauCeti.LieModule.Cohomology.cohomologyIso`:
  isomorphisms induced by an equivariant pair of equivalences.

## Main results

* `TauCeti.LieModule.Cohomology.cochainMap_lie`: `cochainMap` intertwines Lie derivatives.
* `TauCeti.LieModule.Cohomology.cochainMap_d`: `cochainMap` commutes with the Chevalley–Eilenberg
  differential.
* `TauCeti.LieModule.Cohomology.oneCochainEquiv_cochainMap`,
  `TauCeti.LieModule.Cohomology.twoCochainEquiv_cochainMap`,
  `TauCeti.LieModule.Cohomology.cochainMap_twoCochainEquiv_symm`: compatibility with the
  low-degree cochain identifications.
* `TauCeti.LieModule.Cohomology.coe_cohomologyZeroEquiv_cohomologyMap`: in degree zero,
  `cohomologyMap` is the map on invariant vectors.

## References

* C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*,
  Trans. Amer. Math. Soc. 63 (1948), 85–124, §9.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  §7.7.
-/

public section

open AlternatingMap CategoryTheory HomologicalComplex _root_.LieModule.Cohomology

namespace TauCeti.LieModule.Cohomology

universe u v w

section CochainMap

variable {R L L' L'' M M' M'' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
  [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M'']

/-- Pull an `n`-cochain back along a Lie algebra morphism `φ : L' →ₗ⁅R⁆ L` and push its values
forward along a linear map `e : M →ₗ[R] M'`. -/
def cochainMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) →ₗ[R] (L' [⋀^Fin n]→ₗ[R] M') where
  toFun ω := e.compAlternatingMap (ω.compLinearMap φ.toLinearMap)
  map_add' ω η := by
    ext v
    simp
  map_smul' c ω := by
    ext v
    simp

/-- Evaluating `cochainMap e φ n ω` applies `φ` to each argument and `e` to the resulting value. -/
@[simp]
theorem cochainMap_apply (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] M) (v : Fin n → L') :
    cochainMap e φ n ω v = e (ω fun i ↦ φ (v i)) :=
  (rfl)

/-- `cochainMap e φ n` pulls an alternating map back along `φ` and composes it with `e`. -/
theorem cochainMap_eq_compAlternatingMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainMap e φ n ω = e.compAlternatingMap (ω.compLinearMap φ.toLinearMap) :=
  (rfl)

/-- `cochainMap` commutes with reindexing the arguments. -/
@[simp]
theorem cochainMap_domDomCongr (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) {n m : ℕ} (σ : Fin n ≃ Fin m)
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainMap e φ m (ω.domDomCongr σ) = (cochainMap e φ n ω).domDomCongr σ := by
  ext v
  simp [Function.comp_def]

/-- In degree zero, `cochainMap e φ 0` applies `e` to the constant value `ω ![]`. -/
theorem cochainMap_zero_apply (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (ω : L [⋀^Fin 0]→ₗ[R] M) (v : Fin 0 → L') :
    cochainMap e φ 0 ω v = e (ω ![]) := by
  simp [Subsingleton.elim (fun i : Fin 0 ↦ φ (v i)) ![]]

/-- Inserting a first argument `x` into `cochainMap e φ (n + 1) ω` transforms the interior product
`ω.curryLeft (φ x)`. -/
@[simp]
theorem curryLeft_cochainMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) {n : ℕ}
    (ω : L [⋀^Fin (n + 1)]→ₗ[R] M) (x : L') :
    (cochainMap e φ (n + 1) ω).curryLeft x = cochainMap e φ n (ω.curryLeft (φ x)) := by
  simp [cochainMap]

/-- Along the identity of the Lie algebra, `cochainMap e` composes cochains with `e`. -/
theorem coe_cochainMap_lieHomId (e : M →ₗ[R] M') (n : ℕ) :
    ⇑(cochainMap e (LieHom.id : L →ₗ⁅R⁆ L) n) = e.compAlternatingMap :=
  funext fun ω ↦ by ext v; simp

/-- Identity maps on the Lie algebra and coefficients induce the identity on `n`-cochains. -/
@[simp]
theorem cochainMap_id (n : ℕ) :
    cochainMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) n = LinearMap.id := by
  ext ω v
  simp

/-- `cochainMap` composes covariantly in the coefficients and contravariantly in the Lie
algebra. -/
theorem cochainMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L') (n : ℕ) :
    (cochainMap e' ψ n).comp (cochainMap e φ n) =
      cochainMap (e'.comp e) (φ.comp ψ) n := by
  ext ω v
  simp

/-- Transport of `n`-cochains along a Lie equivalence and a linear equivalence of coefficients. -/
def cochainEquiv (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) (n : ℕ) :
    (L [⋀^Fin n]→ₗ[R] M) ≃ₗ[R] (L' [⋀^Fin n]→ₗ[R] M') :=
  LinearEquiv.ofLinearMap (cochainMap e.toLinearMap φ.toLieHom n)
    (cochainMap e.symm.toLinearMap φ.symm.toLieHom n)
    (by
      simpa [e.comp_symm, φ.symm_comp] using
        cochainMap_comp e.symm.toLinearMap e.toLinearMap φ.symm.toLieHom φ.toLieHom n)
    (by
      simpa [e.symm_comp, φ.comp_symm] using
        cochainMap_comp e.toLinearMap e.symm.toLinearMap φ.toLieHom φ.symm.toLieHom n)

@[simp]
theorem cochainEquiv_toLinearMap (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) (n : ℕ) :
    (cochainEquiv e φ n).toLinearMap = cochainMap e.toLinearMap φ.toLieHom n :=
  (rfl)

@[simp]
theorem cochainEquiv_symm_toLinearMap (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) (n : ℕ) :
    (cochainEquiv e φ n).symm.toLinearMap = cochainMap e.symm.toLinearMap φ.symm.toLieHom n :=
  (rfl)

@[simp]
theorem cochainEquiv_apply (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) {n : ℕ}
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainEquiv e φ n ω = cochainMap e.toLinearMap φ.toLieHom n ω :=
  (rfl)

@[simp]
theorem cochainEquiv_symm_apply (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L) {n : ℕ}
    (ω : L' [⋀^Fin n]→ₗ[R] M') :
    (cochainEquiv e φ n).symm ω = cochainMap e.symm.toLinearMap φ.symm.toLieHom n ω :=
  (rfl)

/-- In degree one, `cochainMap` corresponds under `oneCochainEquiv` to precomposition with `φ` and
postcomposition with `e`. -/
theorem oneCochainEquiv_cochainMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (ω : L [⋀^Fin 1]→ₗ[R] M) :
    oneCochainEquiv R L' M' (cochainMap e φ 1 ω) =
      e ∘ₗ oneCochainEquiv R L M ω ∘ₗ φ.toLinearMap := by
  ext x
  simp only [oneCochainEquiv_apply, cochainMap_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap]
  congr 2
  ext i
  exact Fin.cases rfl (fun j ↦ j.elim0) i

/-- In degree two, `cochainMap` corresponds under `twoCochainEquiv` to `twoCochainMap`. -/
theorem twoCochainEquiv_cochainMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (ω : L [⋀^Fin 2]→ₗ[R] M) :
    twoCochainEquiv R L' M' (cochainMap e φ 2 ω) =
      twoCochainMap e φ (twoCochainEquiv R L M ω) := by
  refine DFunLike.ext _ _ fun x ↦ LinearMap.ext fun y ↦ ?_
  rw [twoCochainEquiv_apply, cochainMap_apply, twoCochainMap_apply_apply, twoCochainEquiv_apply]
  congr 2
  ext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i

/-- In degree two, `cochainMap` corresponds under the inverse of `twoCochainEquiv` to
`twoCochainMap`. -/
theorem cochainMap_twoCochainEquiv_symm (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (c : twoCochain R L M) :
    cochainMap e φ 2 ((twoCochainEquiv R L M).symm c) =
      (twoCochainEquiv R L' M').symm (twoCochainMap e φ c) := by
  rw [LinearEquiv.eq_symm_apply, twoCochainEquiv_cochainMap, LinearEquiv.apply_symm_apply]

end CochainMap

section Differential

variable {R L L' M M' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']

/-- When `e` intertwines the action of `φ x` with that of `x`, `cochainMap e φ n` intertwines the
Lie derivatives along `φ x` and `x` on `n`-cochains. -/
theorem cochainMap_lie (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L) {x : L'}
    (he : ∀ m : M, e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainMap e φ n ⁅φ x, ω⁆ = ⁅x, cochainMap e φ n ω⁆ := by
  ext v
  simp only [cochainMap_apply, lie_apply, map_sub, map_sum, he]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (e ∘ ω) ?_
  ext j
  rcases eq_or_ne j i with rfl | hji
  · simp only [Function.update_self, LieHom.map_lie]
  · simp only [Function.update_of_ne hji]

/-- **Naturality of the Chevalley–Eilenberg differential.** When `e` intertwines the module
actions along `φ`, `cochainMap` commutes with `d` in every degree. -/
theorem cochainMap_d (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ)
    (ω : L [⋀^Fin n]→ₗ[R] M) :
    cochainMap e φ (n + 1) (d R L M n ω) = d R L' M' n (cochainMap e φ n ω) := by
  induction n with
  | zero =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_cochainMap, curryLeft_d_zero, curryLeft_d_zero, cochainMap_lie e φ (he x)]
  | succ n ih =>
    refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    rw [curryLeft_cochainMap, curryLeft_d_succ, map_sub, cochainMap_lie e φ (he x), ih,
      curryLeft_d_succ, curryLeft_cochainMap]

/-- `cochainMap` commutes with the Chevalley–Eilenberg differential as linear maps. -/
theorem cochainMap_comp_d (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    (cochainMap e φ (n + 1)).comp (d R L M n) = (d R L' M' n).comp (cochainMap e φ n) :=
  LinearMap.ext (cochainMap_d e φ he n)

omit [LieModule R L M] in
/-- A morphism of `L`-modules intertwines the actions along the identity of `L`, stated with the
coercion to a linear map and `LieHom.id` exactly as in the hypothesis of `cochainMap_d`,
`cochainComplexMap` and `cohomologyMap`. `LieModuleHom.map_lie` agrees with this statement only up
to unfolding these coercions, which rewriting with `cochainComplexMap_f` does not see through. -/
theorem _root_.LieModuleHom.map_lie_lieHomId {N : Type*} [AddCommGroup N] [Module R N]
    [LieRingModule L N] (f : M →ₗ⁅R,L⁆ N) (x : L) (m : M) :
    (f : M →ₗ[R] N) ⁅(LieHom.id : L →ₗ⁅R⁆ L) x, m⁆ = ⁅x, (f : M →ₗ[R] N) m⁆ :=
  f.map_lie x m

end Differential

section Complex

variable {R : Type u} [CommRing R]
variable {L L' L'' : Type v} {M M' M'' : Type w}
  [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  [LieRing L''] [LieAlgebra R L'']
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
  [AddCommGroup M''] [Module R M''] [LieRingModule L'' M''] [LieModule R L'' M'']

/-- The chain map on Chevalley–Eilenberg complexes induced by a Lie algebra morphism
`φ : L' →ₗ⁅R⁆ L` and an intertwining linear map `e : M →ₗ[R] M'`. -/
noncomputable def cochainComplexMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) :
    cochainComplex R L M ⟶ cochainComplex R L' M' :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (cochainMap e φ n)) fun n ↦ by
    rw [cochainComplex_d_succ, cochainComplex_d_succ]
    exact ModuleCat.hom_ext (cochainMap_comp_d e φ he n)

/-- In degree `n`, `cochainComplexMap` acts by `cochainMap e φ n`. -/
@[simp]
theorem cochainComplexMap_f (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    (cochainComplexMap e φ he).f n = ModuleCat.ofHom (cochainMap e φ n) :=
  (rfl)

/-- In degree `n`, the underlying linear map of `cochainComplexMap` is `cochainMap e φ n`. -/
theorem hom_cochainComplexMap_f (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    ConcreteCategory.hom ((cochainComplexMap e φ he).f n) = cochainMap e φ n :=
  (rfl)

/-- Identity maps induce the identity chain map on `cochainComplex`. -/
@[simp]
theorem cochainComplexMap_id
    {he : ∀ (x : L) (m : M),
      (LinearMap.id : M →ₗ[R] M) ⁅(LieHom.id : L →ₗ⁅R⁆ L) x, m⁆ = ⁅x, LinearMap.id m⁆} :
    cochainComplexMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) he =
      𝟙 (cochainComplex R L M) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [cochainComplexMap_f, HomologicalComplex.id_f]
  exact ModuleCat.hom_ext (cochainMap_id n)

/-- `cochainComplexMap` respects composition, covariantly in the coefficients and contravariantly
in the Lie algebra. -/
theorem cochainComplexMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L')
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (he' : ∀ (x : L'') (m' : M'), e' ⁅ψ x, m'⁆ = ⁅x, e' m'⁆) :
    cochainComplexMap e φ he ≫ cochainComplexMap e' ψ he' =
      cochainComplexMap (e'.comp e) (φ.comp ψ)
        (fun x m ↦ by simp [he, he']) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rw [HomologicalComplex.comp_f, cochainComplexMap_f, cochainComplexMap_f, cochainComplexMap_f]
  exact ModuleCat.hom_ext (cochainMap_comp e e' φ ψ n)

/-- Two composites `M ⟶ M' ⟶ M''` and `M ⟶ N ⟶ M''` of coefficient maps that agree, along the same
Lie algebra maps, induce the same composite of chain maps. -/
theorem cochainComplexMap_comp_eq_comp {N : Type w} [AddCommGroup N] [Module R N]
    [LieRingModule L' N] [LieModule R L' N] (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (k : M →ₗ[R] N) (k' : N →ₗ[R] M'') (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L')
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (he' : ∀ (x : L'') (m' : M'), e' ⁅ψ x, m'⁆ = ⁅x, e' m'⁆)
    (hk : ∀ (x : L') (m : M), k ⁅φ x, m⁆ = ⁅x, k m⁆)
    (hk' : ∀ (x : L'') (n : N), k' ⁅ψ x, n⁆ = ⁅x, k' n⁆) (h : e'.comp e = k'.comp k) :
    cochainComplexMap e φ he ≫ cochainComplexMap e' ψ he' =
      cochainComplexMap k φ hk ≫ cochainComplexMap k' ψ hk' := by
  rw [cochainComplexMap_comp, cochainComplexMap_comp]
  -- `congr 1` reduces the goal to `e'.comp e = k'.comp k` and closes it with `h`.
  congr 1

/-- The isomorphism of Chevalley–Eilenberg cochain complexes induced by an equivariant pair of
equivalences. -/
noncomputable def cochainComplexIso (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) :
    cochainComplex R L M ≅ cochainComplex R L' M' where
  hom := cochainComplexMap e.toLinearMap φ.toLieHom he
  inv := cochainComplexMap e.symm.toLinearMap φ.symm.toLieHom (e.symm_lie_eq_of_lie_eq φ he)
  hom_inv_id := by
    rw [cochainComplexMap_comp]
    simp [e.symm_comp, φ.comp_symm]
  inv_hom_id := by
    rw [cochainComplexMap_comp]
    simp [e.comp_symm, φ.symm_comp]

@[simp]
theorem cochainComplexIso_hom (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) :
    (cochainComplexIso e φ he).hom = cochainComplexMap e.toLinearMap φ.toLieHom he :=
  (rfl)

@[simp]
theorem cochainComplexIso_inv (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) :
    (cochainComplexIso e φ he).inv =
      cochainComplexMap e.symm.toLinearMap φ.symm.toLieHom (e.symm_lie_eq_of_lie_eq φ he) :=
  (rfl)

/-- The morphism on degree-`n` Lie algebra cohomology induced by `φ : L' →ₗ⁅R⁆ L` and an
intertwining linear map `e : M →ₗ[R] M'`. -/
noncomputable def cohomologyMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    cohomology R L M n ⟶ cohomology R L' M' n :=
  homologyMap (cochainComplexMap e φ he) n

/-- `cohomologyMap` is the map induced on homology by `cochainComplexMap`. -/
theorem cohomologyMap_def (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    cohomologyMap e φ he n = homologyMap (cochainComplexMap e φ he) n :=
  (rfl)

/-- `cohomologyMap` commutes with `homologyπ` via `cyclesMap`. -/
@[reassoc (attr := simp), elementwise]
theorem homologyπ_cohomologyMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    (cochainComplex R L M).homologyπ n ≫ cohomologyMap e φ he n =
      cyclesMap (cochainComplexMap e φ he) n ≫ (cochainComplex R L' M').homologyπ n :=
  HomologicalComplex.homologyπ_naturality _ _

@[simp]
theorem cohomologyMap_id
    {he : ∀ (x : L) (m : M),
      (LinearMap.id : M →ₗ[R] M) ⁅(LieHom.id : L →ₗ⁅R⁆ L) x, m⁆ = ⁅x, LinearMap.id m⁆}
    (n : ℕ) :
    cohomologyMap (LinearMap.id : M →ₗ[R] M) (LieHom.id : L →ₗ⁅R⁆ L) he n =
      𝟙 (cohomology R L M n) := by
  simp [cohomologyMap]

theorem cohomologyMap_comp (e : M →ₗ[R] M') (e' : M' →ₗ[R] M'')
    (φ : L' →ₗ⁅R⁆ L) (ψ : L'' →ₗ⁅R⁆ L')
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆)
    (he' : ∀ (x : L'') (m' : M'), e' ⁅ψ x, m'⁆ = ⁅x, e' m'⁆) (n : ℕ) :
    cohomologyMap e φ he n ≫ cohomologyMap e' ψ he' n =
      cohomologyMap (e'.comp e) (φ.comp ψ) (fun x m ↦ by simp [he, he']) n := by
  rw [cohomologyMap, cohomologyMap, ← homologyMap_comp, cochainComplexMap_comp, cohomologyMap]

/-- The isomorphism on degree-`n` Lie algebra cohomology induced by an equivariant pair of
equivalences. -/
noncomputable def cohomologyIso (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    cohomology R L M n ≅ cohomology R L' M' n :=
  (homologyFunctor (ModuleCat.{max v w} R) (ComplexShape.up ℕ) n).mapIso (cochainComplexIso e φ he)

@[simp]
theorem cohomologyIso_hom (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    (cohomologyIso e φ he n).hom = cohomologyMap e.toLinearMap φ.toLieHom he n :=
  (rfl)

@[simp]
theorem cohomologyIso_inv (e : M ≃ₗ[R] M') (φ : L' ≃ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (n : ℕ) :
    (cohomologyIso e φ he n).inv =
      cohomologyMap e.symm.toLinearMap φ.symm.toLieHom (e.symm_lie_eq_of_lie_eq φ he) n :=
  (rfl)

/-- In degree zero, `cohomologyMap e φ he` is the map `m ↦ e m` on invariant vectors, under
`cohomologyZeroEquiv`. -/
@[simp]
theorem coe_cohomologyZeroEquiv_cohomologyMap (e : M →ₗ[R] M') (φ : L' →ₗ⁅R⁆ L)
    (he : ∀ (x : L') (m : M), e ⁅φ x, m⁆ = ⁅x, e m⁆) (b : cohomology R L M 0) :
    (cohomologyZeroEquiv R L' M' ((cohomologyMap e φ he 0).hom b) : M') =
      e (cohomologyZeroEquiv R L M b) := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective ((cochainComplex R L M).homologyπ 0)).1
    inferInstance b
  simp only [homologyπ_cohomologyMap_apply, cohomologyZeroEquiv_homologyπ_apply]
  rw [← ModuleCat.comp_apply, cyclesMap_i, ModuleCat.comp_apply, hom_cochainComplexMap_f]
  exact cochainMap_zero_apply e φ _ _

end Complex

end TauCeti.LieModule.Cohomology
