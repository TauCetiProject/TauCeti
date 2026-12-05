/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv

/-!
# Semilinear functoriality of exterior algebras

For a ring homomorphism `a : R →+* R'` between commutative rings and an `a`-semilinear map
`f : M →ₛₗ[a] M'` between modules, `ExteriorAlgebra.semilinearMap f` is the induced ring
homomorphism `⋀[R] M →+* ⋀[R'] M'` extending `a` on scalars and `f` on degree-one generators.

## Main definitions and results

* `ExteriorAlgebra.ringHom_ext`: specialization of `CliffordAlgebra.ringHom_ext` to
  `ExteriorAlgebra R M` in terms of `ExteriorAlgebra.ι R`.
* `ExteriorAlgebra.semilinearMap`, `ExteriorAlgebra.semilinearMap_algebraMap`,
  `ExteriorAlgebra.semilinearMap_ι`, `ExteriorAlgebra.semilinearMap_smul`,
  `ExteriorAlgebra.semilinearMap_linearMap`, `ExteriorAlgebra.semilinearMap_id`,
  `ExteriorAlgebra.semilinearMap_comp`, `ExteriorAlgebra.semilinearMap_comp_apply`,
  `ExteriorAlgebra.map_semilinearMap`,
  `ExteriorAlgebra.semilinearMap_map`,
  `ExteriorAlgebra.semilinearMap_map_smul`,
  `ExteriorAlgebra.semilinearMap_involute`,
  `ExteriorAlgebra.algebraMapInv_semilinearMap`,
  `ExteriorAlgebra.semilinearMap_surjective`: semilinear functoriality of
  `ExteriorAlgebra` and its compatibility with `ExteriorAlgebra.map`, identity, composition,
  grade involution, `algebraMapInv`, and surjectivity.
* `ExteriorAlgebra.semilinearMap_ιMulti`, `ExteriorAlgebra.semilinearMap_mem_exteriorPower`,
  `ExteriorAlgebra.semilinearMapExteriorPower`,
  `ExteriorAlgebra.coe_semilinearMapExteriorPower`,
  `ExteriorAlgebra.semilinearMapExteriorPower_ιMulti`,
  `ExteriorAlgebra.semilinearMapExteriorPower_comp`,
  `ExteriorAlgebra.semilinearMapExteriorPower_comp_apply`,
  `ExteriorAlgebra.semilinearMapExteriorPower_linearMap`,
  `ExteriorAlgebra.semilinearMapExteriorPower_id`: action of `semilinearMap f` on
  `ιMulti` and the `d`-th exterior power `⋀[R]^d M`, together with functoriality and compatibility
  with `exteriorPower.map`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), files `src/Lib/Cohomology/Hodge/Site.lean`
(`New.Variety.exteriorRingHom_ext`, `New.Variety.exteriorMap`, `New.Variety.exteriorMap_iota`,
`New.Variety.exteriorMap_smul`, `New.Variety.exteriorMap_iotaMulti`) and
`src/Lib/PadicComparison/HodgeTate/ExtCocycles.lean`
(`New.Variety.algebraMapInv_exteriorMap`).
-/

public section

open CliffordAlgebra

universe u₁ u₂ u₃ v₁ v₂ v₃

namespace ExteriorAlgebra

section RingHomExt

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- A ring homomorphism out of an exterior algebra is determined by its values on scalars and on
the degree-one generators `ExteriorAlgebra.ι R v`. -/
theorem ringHom_ext {S : Type u₃} [Semiring S] {f g : ExteriorAlgebra R M →+* S}
    (h_scalar : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (h_gen : ∀ v : M, f (ExteriorAlgebra.ι R v) = g (ExteriorAlgebra.ι R v)) :
    f = g :=
  CliffordAlgebra.ringHom_ext h_scalar h_gen

end RingHomExt

section Semilinear

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R' M']
  {a : R →+* R'}

/-- The ring homomorphism `ExteriorAlgebra R M →+* ExteriorAlgebra R' M'` induced by an
`a`-semilinear map `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMap (f : M →ₛₗ[a] M') :
    ExteriorAlgebra R M →+* ExteriorAlgebra R' M' :=
  -- Under `Algebra.compHom _ a`, `r • y = a r • y` definitionally, so `ι R' ∘ₛₗ f` is `R`-linear.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  (ExteriorAlgebra.lift R
    ⟨⟨(ExteriorAlgebra.ι R' ∘ₛₗ f).toAddHom,
      (ExteriorAlgebra.ι R' ∘ₛₗ f).map_smul'⟩, by simp⟩).toRingHom

/-- `semilinearMap f` extends `a` on scalars. -/
@[simp]
theorem semilinearMap_algebraMap (f : M →ₛₗ[a] M') (r : R) :
    semilinearMap f (algebraMap R _ r) = algebraMap R' _ (a r) := by
  -- Under `Algebra.compHom _ a`, `algebraMap R _ r` is `a r` embedded into the target.
  let : Algebra R (ExteriorAlgebra R' M') := Algebra.compHom _ a
  exact (ExteriorAlgebra.lift R _).commutes r

/-- `semilinearMap f` sends a generator `ι R v` to `ι R' (f v)`. -/
@[simp]
theorem semilinearMap_ι (f : M →ₛₗ[a] M') (v : M) :
    semilinearMap f (ExteriorAlgebra.ι R v) = ExteriorAlgebra.ι R' (f v) := by
  simp [semilinearMap]

/-- `semilinearMap f` is `a`-semilinear on scalar multiplication. -/
@[simp]
theorem semilinearMap_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (r • x) = a r • semilinearMap f x := by
  rw [Algebra.smul_def, map_mul, semilinearMap_algebraMap, ← Algebra.smul_def]

/-- Composition law for `semilinearMap` on two composable semilinear maps. -/
theorem semilinearMap_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') :
    semilinearMap (g ∘ₛₗ f) = (semilinearMap g).comp (semilinearMap f) :=
  ringHom_ext
    (fun r ↦ by simp [RingHomCompTriple.comp_apply (σ₁₂ := a) (σ₂₃ := b) (σ₁₃ := c)])
    (fun v ↦ by simp)

/-- Applied composition law for `semilinearMap`. -/
theorem semilinearMap_comp_apply {R'' : Type u₃} {M'' : Type v₃} [CommRing R''] [AddCommGroup M'']
    [Module R'' M''] {b : R' →+* R''} {c : R →+* R''} [RingHomCompTriple a b c]
    (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap (g ∘ₛₗ f) x = semilinearMap g (semilinearMap f x) :=
  DFunLike.congr_fun (semilinearMap_comp g f) x

/-- `semilinearMap f` commutes with the grade involution `CliffordAlgebra.involute`. -/
@[simp]
theorem semilinearMap_involute (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    semilinearMap f (involute x) = involute (semilinearMap f x) := by
  have h : (semilinearMap f).comp involute.toRingHom =
      involute.toRingHom.comp (semilinearMap f) :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)
  exact DFunLike.congr_fun h x

/-- `semilinearMap f` acts on the scalar (degree-zero) component via `a`. -/
@[simp]
theorem algebraMapInv_semilinearMap (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (semilinearMap f x) =
      a (ExteriorAlgebra.algebraMapInv x) := by
  have h : (ExteriorAlgebra.algebraMapInv (R := R') (M := M')).toRingHom.comp
        (semilinearMap f) =
      a.comp (ExteriorAlgebra.algebraMapInv (R := R) (M := M)).toRingHom :=
    ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp [ExteriorAlgebra.algebraMapInv_ι])
  exact DFunLike.congr_fun h x

/-- If `a` and `f` are surjective, then `semilinearMap f` is surjective. -/
theorem semilinearMap_surjective (f : M →ₛₗ[a] M') (ha : Function.Surjective a)
    (hf : Function.Surjective f) : Function.Surjective (semilinearMap f) := by
  intro y
  induction y using ExteriorAlgebra.induction with
  | algebraMap r' =>
    obtain ⟨r, rfl⟩ := ha r'
    exact ⟨algebraMap R _ r, semilinearMap_algebraMap f r⟩
  | ι m' =>
    obtain ⟨m, rfl⟩ := hf m'
    exact ⟨ExteriorAlgebra.ι R m, semilinearMap_ι f m⟩
  | mul x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' * y', map_mul (semilinearMap f) x' y'⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add (semilinearMap f) x' y'⟩

/-- `semilinearMap f` sends the `d`-fold wedge `ιMulti R d v` to `ιMulti R' d (f ∘ v)`. -/
@[simp]
theorem semilinearMap_ιMulti (f : M →ₛₗ[a] M') {d : ℕ} (v : Fin d → M) :
    semilinearMap f (ιMulti R d v) = ιMulti R' d (f ∘ v) := by
  simp [ιMulti_apply, map_list_prod, Function.comp_def]

/-- `semilinearMap f` maps the `d`-th exterior power `⋀[R]^d M` into `⋀[R']^d M'`. -/
theorem semilinearMap_mem_exteriorPower (f : M →ₛₗ[a] M') {d : ℕ} {x : ExteriorAlgebra R M}
    (hx : x ∈ ⋀[R]^d M) : semilinearMap f x ∈ ⋀[R']^d M' := by
  rw [← exteriorPower.ιMulti_span_fixedDegree] at hx ⊢
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r _ _ hu ↦ by rw [semilinearMap_smul]; exact Submodule.smul_mem _ (a r) hu) hx
  rintro _ ⟨v, rfl⟩
  rw [semilinearMap_ιMulti]
  exact Submodule.subset_span ⟨f ∘ v, rfl⟩

/-- The `a`-semilinear map `(⋀[R]^d M) →ₛₗ[a] (⋀[R']^d M')` induced by `f : M →ₛₗ[a] M'`. -/
noncomputable def semilinearMapExteriorPower (f : M →ₛₗ[a] M') (d : ℕ) :
    (⋀[R]^d M) →ₛₗ[a] (⋀[R']^d M') where
  toFun x := ⟨semilinearMap f x.val, semilinearMap_mem_exteriorPower f x.property⟩
  map_add' x y := Subtype.ext (map_add (semilinearMap f) x.val y.val)
  map_smul' r x := Subtype.ext (semilinearMap_smul f r x.val)

/-- Evaluating `semilinearMapExteriorPower f d` commutes with coercion to `ExteriorAlgebra`. -/
@[simp]
theorem coe_semilinearMapExteriorPower (f : M →ₛₗ[a] M') (d : ℕ) (x : ⋀[R]^d M) :
    (semilinearMapExteriorPower f d x : ExteriorAlgebra R' M') = semilinearMap f x.val := by rfl

/-- `semilinearMapExteriorPower f d` sends `exteriorPower.ιMulti R d v` to
`exteriorPower.ιMulti R' d (f ∘ v)`. -/
@[simp]
theorem semilinearMapExteriorPower_ιMulti (f : M →ₛₗ[a] M') (d : ℕ) (v : Fin d → M) :
    semilinearMapExteriorPower f d (exteriorPower.ιMulti R d v) =
      exteriorPower.ιMulti R' d (f ∘ v) := by exact Subtype.ext (semilinearMap_ιMulti f v)

/-- Composition law for `semilinearMapExteriorPower` on two composable semilinear maps. -/
theorem semilinearMapExteriorPower_comp {R'' : Type u₃} {M'' : Type v₃} [CommRing R'']
    [AddCommGroup M''] [Module R'' M''] {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (d : ℕ) :
    semilinearMapExteriorPower (g ∘ₛₗ f) d =
      (semilinearMapExteriorPower g d).comp (semilinearMapExteriorPower f d) :=
  LinearMap.ext fun x ↦ Subtype.ext (semilinearMap_comp_apply g f x.val)

/-- Applied composition law for `semilinearMapExteriorPower`. -/
theorem semilinearMapExteriorPower_comp_apply {R'' : Type u₃} {M'' : Type v₃} [CommRing R'']
    [AddCommGroup M''] [Module R'' M''] {b : R' →+* R''} {c : R →+* R''}
    [RingHomCompTriple a b c] (g : M' →ₛₗ[b] M'') (f : M →ₛₗ[a] M') (d : ℕ) (x : ⋀[R]^d M) :
    semilinearMapExteriorPower (g ∘ₛₗ f) d x =
      semilinearMapExteriorPower g d (semilinearMapExteriorPower f d x) :=
  DFunLike.congr_fun (semilinearMapExteriorPower_comp g f d) x

end Semilinear

section Linear

variable {R : Type u₁} {M : Type v₁} {M' : Type v₂}
  [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']

/-- On an `R`-linear map, `semilinearMap` agrees with Mathlib's `ExteriorAlgebra.map`. -/
@[simp]
theorem semilinearMap_linearMap (f : M →ₗ[R] M') :
    semilinearMap f = (ExteriorAlgebra.map f).toRingHom :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- On an `R`-linear map, `semilinearMapExteriorPower` agrees with Mathlib's
`exteriorPower.map`. -/
@[simp]
theorem semilinearMapExteriorPower_linearMap (f : M →ₗ[R] M') (d : ℕ) :
    semilinearMapExteriorPower f d = exteriorPower.map d f :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp [exteriorPower.coe_map])

end Linear

section LinearComp

variable {R : Type u₁} {R' : Type u₂} {M : Type v₁} {M' : Type v₂} {M'' : Type v₃}
  [CommRing R] [CommRing R'] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R' M'] [Module R' M''] {a : R →+* R'}

/-- Postcomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (g ∘ₛₗ f)`. -/
@[simp]
theorem map_semilinearMap (g : M' →ₗ[R'] M'') (f : M →ₛₗ[a] M') (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map g (semilinearMap f x) = semilinearMap (g ∘ₛₗ f) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply g f x).symm

/-- Precomposing `semilinearMap f` with `ExteriorAlgebra.map g` gives `semilinearMap (f ∘ₛₗ g)`. -/
@[simp]
theorem semilinearMap_map {M₁ : Type v₃} [AddCommGroup M₁] [Module R M₁]
    (f : M₁ →ₛₗ[a] M') (g : M →ₗ[R] M₁) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map g x) = semilinearMap (f ∘ₛₗ g) x := by
  simpa [semilinearMap_linearMap] using (semilinearMap_comp_apply f g x).symm

/-- For any semilinear map `f : M →ₛₗ[a] M'`, `semilinearMap f` intertwines module scaling
`ExteriorAlgebra.map (r • LinearMap.id)` with `ExteriorAlgebra.map (a r • LinearMap.id)`. -/
theorem semilinearMap_map_smul (f : M →ₛₗ[a] M') (r : R) (x : ExteriorAlgebra R M) :
    semilinearMap f (ExteriorAlgebra.map (r • LinearMap.id) x) =
      ExteriorAlgebra.map (a r • LinearMap.id) (semilinearMap f x) := by
  rw [semilinearMap_map, map_semilinearMap]
  congr 2
  ext m
  simp

end LinearComp

section Id

variable {R : Type u₁} {M : Type v₁} [CommRing R] [AddCommGroup M] [Module R M]

/-- The identity linear map induces the identity ring homomorphism on `ExteriorAlgebra R M`. -/
theorem semilinearMap_id :
    semilinearMap (LinearMap.id : M →ₗ[R] M) = RingHom.id (ExteriorAlgebra R M) := by
  simp

/-- The identity linear map induces the identity on `⋀[R]^d M`. -/
@[simp]
theorem semilinearMapExteriorPower_id (d : ℕ) :
    semilinearMapExteriorPower (LinearMap.id : M →ₗ[R] M) d = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

end Id

end ExteriorAlgebra
