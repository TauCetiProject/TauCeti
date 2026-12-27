/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Semilinear maps out of an extension of scalars

Let `f : R → S` and `σ : S → S'` be homomorphisms of commutative rings, `M` an `R`-module and `N` an
`S'`-module. A map `S ⊗_{R,f} M → N` that is semilinear along `σ` is determined by its values on
the elements `1 ⊗ m`, and each map `M → N` that is semilinear along `σ ∘ f` extends to one. For
`σ = id` this is `ModuleCat.extendScalarsHomEquivSemilinearMap`. The composite `σ ∘ f` is a variable
`f'` with a hypothesis, because in applications it often agrees with a given homomorphism only by a
theorem.

## Main definitions

* `ModuleCat.ExtendScalars.liftSemilinear`: the map `s ⊗ m ↦ σ s • g m`, for `g` semilinear along
  `f' = σ ∘ f`.
* `ModuleCat.ExtendScalars.mapRingHom`: the map `S ⊗_{R,f} M → S' ⊗_{R,f'} M`, `s ⊗ m ↦ σ s ⊗ m`,
  for `f' = σ ∘ f`.

## Main results

* `ModuleCat.ExtendScalars.semilinearMap_ext`: a semilinear map out of `S ⊗_{R,f} M` is determined
  by its values on `1 ⊗ m`.

## References

* N. Bourbaki, *Algebra I*, Chapter II, §5.1.
-/

public section

universe u₁ u₂ u₃ v

namespace ModuleCat.ExtendScalars

open scoped ChangeOfRings

variable {R : Type u₁} {S : Type u₂} {S' : Type u₃} [CommRing R] [CommRing S] [CommRing S']
  {f : R →+* S} {f' : R →+* S'} {σ : S →+* S'} {M : ModuleCat.{v} R}
  {N : Type*} [AddCommMonoid N] [Module S' N]

/-- A semilinear map out of an extension of scalars is determined by its values on `1 ⊗ m`. -/
theorem semilinearMap_ext {p q : (extendScalars f).obj M →ₛₗ[σ] N}
    (h : ∀ m, p (oneTmul f M m) = q (oneTmul f M m)) : p = q := by
  refine LinearMap.ext_on (span_range_oneTmul f M) ?_
  rintro _ ⟨m, rfl⟩
  exact h m

/-- The extension of a map `g : M → N`, semilinear along `f' = σ ∘ f`, to a map
`S ⊗_{R,f} M → N`, `s ⊗ m ↦ σ s • g m`, semilinear along `σ`. -/
noncomputable def liftSemilinear (σ : S →+* S') (h : σ.comp f = f') (g : M →ₛₗ[f'] N) :
    (extendScalars f).obj M →ₛₗ[σ] N :=
  letI := f.toAlgebra
  let φ : TensorProduct R S M →+ N := TensorProduct.liftAddHom
    { toFun s := (DistribSMul.toAddMonoidHom N (σ s)).comp g.toAddMonoidHom
      map_zero' := by ext; simp
      map_add' s t := by ext; simp [add_smul] }
    fun r s m ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, ← h, mul_smul, mul_comm]
  have hφ (s : S) (x : TensorProduct R S M) : φ (s • x) = σ s • φ x := by
    induction x using TensorProduct.inductionOn with
    | tmul t m => simp [φ, TensorProduct.smul_tmul', mul_smul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := hφ }

/-- The extension of `g` sends `s ⊗ m` to `σ s • g m`. -/
@[simp]
theorem liftSemilinear_tmul (h : σ.comp f = f') (g : M →ₛₗ[f'] N) (s : S) (m : M) :
    liftSemilinear σ h g (s ⊗ₜ[R,f] m) = σ s • g m :=
  (rfl)

/-- The extension of `g` sends `1 ⊗ m` to `g m`. -/
@[simp]
theorem liftSemilinear_oneTmul (h : σ.comp f = f') (g : M →ₛₗ[f'] N) (m : M) :
    liftSemilinear σ h g (oneTmul f M m) = g m :=
  (congrArg (liftSemilinear σ h g) (oneTmul_apply f M m)).trans
    ((liftSemilinear_tmul h g 1 m).trans (by rw [map_one, one_smul]))

variable (M) in
/-- The change of the ring in an extension of scalars: the map `S ⊗_{R,f} M → S' ⊗_{R,f'} M`,
`s ⊗ m ↦ σ s ⊗ m`, for `f' = σ ∘ f`. It is semilinear along `σ`. -/
noncomputable def mapRingHom (σ : S →+* S') (h : σ.comp f = f') :
    (extendScalars f).obj M →ₛₗ[σ] (extendScalars f').obj M :=
  liftSemilinear σ h (oneTmul f' M)

/-- The change of the ring sends `1 ⊗ m` to `1 ⊗ m`. -/
@[simp]
theorem mapRingHom_oneTmul (h : σ.comp f = f') (m : M) :
    mapRingHom M σ h (oneTmul f M m) = oneTmul f' M m :=
  liftSemilinear_oneTmul h _ m

/-- The change of the ring sends `s ⊗ m` to `σ s ⊗ m`. -/
@[simp]
theorem mapRingHom_tmul (h : σ.comp f = f') (s : S) (m : M) :
    mapRingHom M σ h (s ⊗ₜ[R,f] m) = σ s ⊗ₜ[R,f'] m :=
  (liftSemilinear_tmul h _ s m).trans
    ((congrArg (σ s • ·) (oneTmul_apply f' M m)).trans (smul_one_tmul f' (σ s) m))

/-- The change of the ring along the identity is the identity. -/
@[simp]
theorem mapRingHom_id (x : (extendScalars f).obj M) :
    mapRingHom M (.id S) (RingHom.id_comp f) x = x :=
  LinearMap.congr_fun (semilinearMap_ext (q := LinearMap.id) fun m ↦ by simp) x

/-- Two changes of the ring compose. The composite `τ ∘ σ` is a variable `υ`, because the maps along
two equal homomorphisms have different types. -/
theorem mapRingHom_mapRingHom {S'' : Type*} [CommRing S''] {τ : S' →+* S''} {υ : S →+* S''}
    {f'' : R →+* S''} (hυ : τ.comp σ = υ) (h : σ.comp f = f') (h' : τ.comp f' = f'')
    (x : (extendScalars f).obj M) :
    mapRingHom M τ h' (mapRingHom M σ h x) =
      mapRingHom M υ (by rw [← hυ, RingHom.comp_assoc, h, h']) x :=
  haveI : RingHomCompTriple σ τ υ := ⟨hυ⟩
  LinearMap.congr_fun (semilinearMap_ext (p := (mapRingHom M τ h').comp (mapRingHom M σ h))
    fun m ↦ by simp) x

end ModuleCat.ExtendScalars
