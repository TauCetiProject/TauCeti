/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Extension of scalars preserves projective representations

Let `ρ` be a representation of a monoid `G` over a commutative ring `A`, and let `L` be a
commutative `A`-algebra. If the `A[G]`-module of `ρ` is projective, then so is the `L[G]`-module of
`L ⊗[A] ρ`. Indeed `ρ` is a retract of a free representation `A[G]^(X)`, and the scalar extension of
that one is `L[G]^(X)`.

## Main results

* `Representation.baseChangeFreeEquiv`: `L ⊗[A] A[G]^(X) ≃ L[G]^(X)`.
* `Representation.moduleProjective_asModule_baseChange`: the `L[G]`-module of `L ⊗[A] ρ` is
  projective if the `A[G]`-module of `ρ` is.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {A G : Type*} [CommRing A] [Monoid G] (L : Type*) [CommRing L] [Algebra A L]

/-- **The scalar extension of a free representation is free**: `L ⊗[A] A[G]^(X) ≃ L[G]^(X)`. Both
sides have a basis indexed by pairs of an element of `X` and an element of `G`, on which `G` acts by
left multiplication. -/
noncomputable def baseChangeFreeEquiv (X : Type*) :
    (baseChange L (free A G X)).Equiv (free L G X) :=
  .mk (((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L).equiv
      (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) (.refl _))
    fun g ↦ ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L).ext fun i ↦ by
      -- On each side `g` sends the basis vector at `⟨x, a⟩` to the one at `⟨x, g * a⟩`.
      have hA : baseChange L (free A G X) g
          ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L i) =
            (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L ⟨i.1, g * i.2⟩ := by
        simp [baseChange_apply]
      have hL : free L G X g ((Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) i) =
          (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L) ⟨i.1, g * i.2⟩ := by
        simp
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [hA, Module.Basis.equiv_apply, Module.Basis.equiv_apply, _root_.Equiv.refl_apply,
        _root_.Equiv.refl_apply, hL]

/-- The equivalence `L ⊗[A] A[G]^(X) ≃ L[G]^(X)` on the pure tensors that span its source. -/
@[simp]
theorem baseChangeFreeEquiv_tmul_single_single {X : Type*} (a : L) (x : X) (g : G) (r : A) :
    baseChangeFreeEquiv L X (a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r)) =
      Finsupp.single x (MonoidAlgebra.single g (r • a)) := by
  let b := (Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G A).baseChange L
  let c := Finsupp.basis fun _ : X ↦ MonoidAlgebra.basis G L
  have hb : a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r) = (r • a) • b ⟨x, g⟩ := by
    simp [b, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  -- The underlying linear equivalence of `baseChangeFreeEquiv` is the one between the two bases.
  have he (y : L ⊗[A] (X →₀ A[G])) : baseChangeFreeEquiv L X y = b.equiv c (.refl _) y := rfl
  rw [he]
  calc b.equiv c (.refl _) (a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g r))
    _ = (r • a) • c ⟨x, g⟩ := by rw [hb, map_smul, b.equiv_apply, _root_.Equiv.refl_apply]
    _ = _ := by simp [c]

/-- The inverse of `L ⊗[A] A[G]^(X) ≃ L[G]^(X)` moves the coefficient of a basis vector to the
first factor. -/
@[simp]
theorem baseChangeFreeEquiv_symm_single_single {X : Type*} (a : L) (x : X) (g : G) :
    (baseChangeFreeEquiv (A := A) L X).symm (Finsupp.single x (MonoidAlgebra.single g a)) =
      a ⊗ₜ[A] Finsupp.single x (MonoidAlgebra.single g 1) :=
  (baseChangeFreeEquiv L X).toLinearEquiv.symm_apply_eq.mpr <| by
    simp

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- **Extension of scalars preserves projectivity.** If the `A[G]`-module of `ρ` is projective, then
so is the `L[G]`-module of `L ⊗[A] ρ`. -/
instance moduleProjective_asModule_baseChange [Module.Projective A[G] ρ.asModule] :
    Module.Projective L[G] (baseChange L ρ).asModule := by
  obtain ⟨F, S, hFS⟩ := ρ.exists_retract_free_of_projective
  have : Module.Free L[G] (free L G V).asModule := free_asModule_free L G V
  have : Module.Projective L[G] (baseChange L (free A G V)).asModule :=
    .of_equiv (TauCeti.Representation.asModuleLinearEquivOfEquiv (baseChangeFreeEquiv L V)).symm
  refine .of_split (IntertwiningMap.equivLinearMapAsModule _ _ (S.baseChange L))
    (IntertwiningMap.equivLinearMapAsModule _ _ (F.baseChange L)) ?_
  have h : (F.baseChange L).comp (S.baseChange L) = .id (baseChange L ρ) :=
    IntertwiningMap.ext (TensorProduct.AlgebraTensorModule.curry_injective (by ext v; simp [hFS]))
  rw [← IntertwiningMap.equivLinearMapAsModule_comp, h]
  ext v
  rw [IntertwiningMap.equivLinearMapAsModule_apply, LinearMap.id_apply]
  -- The vectors of `(baseChange L ρ).asModule` are those of `L ⊗[A] V`.
  exact IntertwiningMap.id_apply (ρ := baseChange L ρ) v

end Representation
