/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Idempotent
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange

/-!
# Functoriality of the projective `K₀` of a ring

A ring homomorphism `f : R →+* S` of possibly noncommutative rings induces a homomorphism

```text
K₀(f) : K₀(R) →+ K₀(S),   [P] ↦ [P ⊗_R S],
```

of the projective `K₀`-groups of finitely generated projective right modules
(`TauCeti.KZero`). A right `R`-module is a left `Rᵐᵒᵖ`-module, and `P ⊗_R S` is the balanced
extension of scalars `Sᵐᵒᵖ ⊗_{Rᵐᵒᵖ} P` along `fᵐᵒᵖ : Rᵐᵒᵖ →+* Sᵐᵒᵖ`; extension of scalars
preserves finitely generated projective modules without any flatness hypothesis, and it is
additive, so it descends to split Grothendieck groups. The construction is covariantly functorial:
`K₀(id) = id` and `K₀(g ∘ f) = K₀(g) ∘ K₀(f)`. The composition law comes from the natural
isomorphism `RingHom.finiteProjectiveModulesExtendScalarsOfCompIso` between extension of scalars
along a composite and repeated extension.

On generators, `K₀(f)` sends the free module of rank one `[R]` to `[S]`, and in the idempotent
description of `K₀` (`TauCeti.IdempotentMonoid.kZeroEquiv`) it applies `f` to the entries: the
class `[eRⁿ]` of the image of an idempotent matrix `e` goes to the class `[f(e)Sⁿ]`.

## Main definitions

* `TauCeti.KZero.map f`: the homomorphism `K₀(R) →+ K₀(S)` induced by a ring homomorphism `f`.

## Main results

* `TauCeti.KZero.map_of_linearEquiv`: `K₀(f)` sends `[P]` to the class of any module isomorphic to
  `P ⊗_R S`.
* `TauCeti.KZero.map_id`, `TauCeti.KZero.map_comp`: functoriality.
* `TauCeti.KZero.mapEquiv`: the isomorphism `K₀(R) ≃+ K₀(S)` of a ring isomorphism.
* `TauCeti.KZero.map_of_finiteProjectiveModulesRegular`: `[R] ↦ [S]`.
* `TauCeti.KZero.map_kZeroEquiv_of_mk`: `[eRⁿ] ↦ [f(e)Sⁿ]` for an idempotent matrix `e`.
* `TauCeti.KZero.map_toKZero`: `K₀(f)` is induced by the map `V(f) : V(R) → V(S)` of idempotent
  monoids.
* `TauCeti.KZero.map_surjective_of_idempotentMonoid_map_surjective`: `K₀(f)` is surjective when
  `V(f)` is.
* `TauCeti.KZero.map_comp_kZeroEquiv`, `TauCeti.KZero.map_injective_iff`,
  `TauCeti.KZero.map_surjective_iff`: `K₀(f)` is the group completion of `V(f)`, and is injective or
  surjective exactly when that is.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Chapter II, §2.8 and
  Example 2.8.1, pp. 12–13, for the functoriality of `K₀` by extension of scalars.
* J. Rosenberg, *Algebraic K-Theory and Its Applications*, §1.2, for its description on
  idempotent matrices.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory _root_.Matrix _root_.LinearMap _root_.Algebra

universe u

namespace KZero

variable {R S T : Type u} [Ring R] [Ring S] [Ring T]

/-- **The homomorphism of `K₀` induced by a ring homomorphism** `f : R →+* S`. It sends the class
of a finitely generated projective right `R`-module `P` to the class of `P ⊗_R S`, the extension
of scalars of the left `Rᵐᵒᵖ`-module `P` along `fᵐᵒᵖ : Rᵐᵒᵖ →+* Sᵐᵒᵖ`
(`TauCeti.KZero.map_of_linearEquiv`). -/
def map (f : R →+* S) : KZero R →+ KZero S :=
  SplitK0.map.{u, u} (RingHom.op f).finiteProjectiveModulesExtendScalars

/-- `K₀(f)` sends the class of `P` to the class of its extension of scalars. -/
@[simp]
theorem map_of (f : R →+* S) (P : FiniteProjectiveRight R) :
    map f (SplitK0.of P) =
      SplitK0.of.{u} ((RingHom.op f).finiteProjectiveModulesExtendScalars.obj P) :=
  SplitK0.map_of.{u, u} _ P

/-- `K₀(f)` is the map of split Grothendieck groups induced by extension of scalars along
`fᵐᵒᵖ`. -/
theorem map_eq_splitK0Map (f : R →+* S) :
    map f = SplitK0.map.{u, u} (RingHom.op f).finiteProjectiveModulesExtendScalars :=
  SplitK0.hom_ext fun P ↦ by rw [map_of, SplitK0.map_of]

/-- `K₀(f)` sends the class of `P` to the class of any finitely generated projective right
`S`-module isomorphic to `P ⊗_R S`, the balanced extension along `fᵐᵒᵖ`. -/
theorem map_of_linearEquiv (f : R →+* S) (P : FiniteProjectiveRight R)
    (Q : FiniteProjectiveRight S) (θ : BalancedExtension (RingHom.op f) P.obj ≃ₗ[Sᵐᵒᵖ] Q.obj) :
    map f (SplitK0.of P) = SplitK0.of.{u} Q :=
  (map_of f P).trans (SplitK0.of_extendScalars_obj θ)

variable (R) in
/-- Extension of scalars along the identity induces the identity on `K₀`. -/
@[simp]
theorem map_id : map (RingHom.id R) = AddMonoidHom.id (KZero R) :=
  SplitK0.hom_ext fun P ↦ map_of_linearEquiv _ P P
    ((BalancedExtension.congrRingHom (RingHom.ext fun _ ↦ rfl)).trans
      (BalancedExtension.lid Rᵐᵒᵖ P.obj))

/-- Extension of scalars along a composite `g ∘ f` induces the composite of the maps induced by
`f` and by `g`. -/
theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) :=
  (SplitK0.map_congr.{u, u} fun P ↦ ⟨(RingHom.finiteProjectiveModulesExtendScalarsOfCompIso
    (RingHom.op f) (RingHom.op g) _ (RingHom.ext fun _ ↦ rfl)).app P⟩).trans
      (SplitK0.map_comp.{u, u, u} _ _)

/-- Applying the maps induced by `f` and then by `g` is applying the map induced by `g ∘ f`. -/
@[simp]
theorem map_map (f : R →+* S) (g : S →+* T) (x : KZero R) :
    map g (map f x) = map (g.comp f) x := by
  rw [map_comp, AddMonoidHom.comp_apply]

/-- **The isomorphism on `K₀` of a ring isomorphism.** -/
def mapEquiv (e : R ≃+* S) : KZero R ≃+ KZero S :=
  (map (e : R →+* S)).toAddEquiv (map (e.symm : S →+* R))
    (by rw [← map_comp, RingEquiv.symm_comp, map_id])
    (by rw [← map_comp, RingEquiv.comp_symm, map_id])

/-- The isomorphism on `K₀` of a ring isomorphism is the map of the underlying homomorphism. -/
@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : KZero R) : mapEquiv e x = map (e : R →+* S) x :=
  (rfl)

/-- The inverse of the isomorphism on `K₀` of a ring isomorphism is that of its inverse. -/
@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv e.symm :=
  AddEquiv.ext fun x ↦ by simp [AddEquiv.symm_apply_eq]

/-- The identity ring isomorphism induces the identity of `K₀`. -/
@[simp]
theorem mapEquiv_refl : mapEquiv (RingEquiv.refl R) = AddEquiv.refl (KZero R) :=
  AddEquiv.ext fun x ↦ by simp

/-- A composite of ring isomorphisms induces the composite isomorphism on `K₀`. -/
theorem mapEquiv_trans (e : R ≃+* S) (e' : S ≃+* T) :
    mapEquiv (e.trans e') = (mapEquiv e).trans (mapEquiv e') :=
  AddEquiv.ext fun x ↦ by simp

-- Not `@[simp]`: `simp` proves it from `TauCeti.KZero.map_of` and
-- `TauCeti.SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular`.
/-- `K₀(f)` sends the class `[R]` of the free right module of rank one to `[S]`. -/
theorem map_of_finiteProjectiveModulesRegular (f : R →+* S) :
    map f (SplitK0.of (finiteProjectiveModulesRegular Rᵐᵒᵖ)) =
      SplitK0.of.{u} (finiteProjectiveModulesRegular Sᵐᵒᵖ) :=
  (map_of f _).trans (SplitK0.of_extendScalars_obj_finiteProjectiveModulesRegular _)

/-- `TauCeti.KZero.map_kZeroEquiv_of_mk` for matrices indexed by `Fin n`, whose images are
modules in the universe of the rings. -/
private theorem map_kZeroEquiv_of_mk_fin {n : ℕ} (f : R →+* S) {e : Matrix (Fin n) (Fin n) R}
    (he : IsIdempotentElem e) :
    map f (IdempotentMonoid.kZeroEquiv R (GrothendieckAddGroup.of (IdempotentMonoid.mk e he))) =
      IdempotentMonoid.kZeroEquiv S
        (GrothendieckAddGroup.of (IdempotentMonoid.mk (e.map f) (he.matrix_map f))) := by
  -- Over the opposite ring, `eRⁿ` is the image of the row action of the transpose of `e`.
  have he' := he.matrix_transpose_map_op
  have hfe' := (he.matrix_map f).matrix_transpose_map_op
  let X : FiniteProjectiveRight R :=
    ⟨ModuleCat.of Rᵐᵒᵖ (range (eᵀ.map MulOpposite.op).vecMulLinear),
      finiteProjectiveModules_iff.2 ⟨inferInstance, he'.projective_range_vecMulLinear⟩⟩
  let Y : FiniteProjectiveRight S :=
    ⟨ModuleCat.of Sᵐᵒᵖ (range ((e.map f)ᵀ.map MulOpposite.op).vecMulLinear),
      finiteProjectiveModules_iff.2 ⟨inferInstance, hfe'.projective_range_vecMulLinear⟩⟩
  have hmap : (eᵀ.map MulOpposite.op).map (RingHom.op f) = (e.map f)ᵀ.map MulOpposite.op :=
    Matrix.ext fun _ _ ↦ rfl
  rw [IdempotentMonoid.kZeroEquiv_of_mk he X (rangeVecMulLinearTransposeMapOpEquiv e),
    IdempotentMonoid.kZeroEquiv_of_mk (he.matrix_map f) Y
      (rangeVecMulLinearTransposeMapOpEquiv (e.map f))]
  exact map_of_linearEquiv f X Y
    ((BalancedExtension.rangeVecMulLinearEquiv (RingHom.op f) he').trans
      (LinearEquiv.ofEq _ _ (by rw [hmap])))

-- Not `@[simp]`: the simp normal form of `Algebra.GrothendieckAddGroup.of x` is
-- `AddLocalization.addMonoidOf ⊤ x`, as for `Algebra.GrothendieckAddGroup.lift_of`.
/-- **`K₀(f)` on idempotent matrices.** For an idempotent matrix `e` over `R`, `K₀(f)` sends the
class `[eRⁿ]` of the image of `e` acting on column vectors to the class `[f(e)Sⁿ]` of the image of
the matrix `f(e)`; in terms of the idempotent monoid, it applies `f` to the entries of `e`. -/
theorem map_kZeroEquiv_of_mk {ι : Type*} [Fintype ι] (f : R →+* S) {e : Matrix ι ι R}
    (he : IsIdempotentElem e) :
    map f (IdempotentMonoid.kZeroEquiv R (GrothendieckAddGroup.of (IdempotentMonoid.mk e he))) =
      IdempotentMonoid.kZeroEquiv S
        (GrothendieckAddGroup.of (IdempotentMonoid.mk (e.map f) (he.matrix_map f))) := by
  -- Relabel the indices by `Fin (card ι)`, which does not change the classes.
  let σ := (Fintype.equivFin ι).symm
  have h := idempotentEquivalent_submatrix he σ
  have hf := idempotentEquivalent_submatrix (he.matrix_map f) σ
  rw [IdempotentMonoid.mk_eq_mk h, IdempotentMonoid.mk_eq_mk hf,
    map_kZeroEquiv_of_mk_fin f h.isIdempotentElem_right]
  simp only [submatrix_map]

/-- **`K₀(f)` on the idempotent monoid**: it is induced by applying `f` to the entries of
idempotent matrices. -/
@[simp]
theorem map_toKZero (f : R →+* S) (x : IdempotentMonoid R) :
    map f (IdempotentMonoid.toKZero R x) =
      IdempotentMonoid.toKZero S (IdempotentMonoid.map f.toNonUnitalRingHom x) := by
  rw [map_eq_splitK0Map, IdempotentMonoid.map_toKZero]

/-- If `V(R) → V(S)` is surjective, that is, if every idempotent matrix over `S` is equivalent to
the image of one over `R`, then `K₀(R) → K₀(S)` is surjective. -/
theorem map_surjective_of_idempotentMonoid_map_surjective {f : R →+* S}
    (h : Function.Surjective (IdempotentMonoid.map f.toNonUnitalRingHom)) :
    Function.Surjective (map f) := by
  intro y
  obtain ⟨a, b, rfl⟩ := IdempotentMonoid.exists_eq_toKZero_sub_toKZero y
  obtain ⟨a, rfl⟩ := h a
  obtain ⟨b, rfl⟩ := h b
  exact ⟨IdempotentMonoid.toKZero R a - IdempotentMonoid.toKZero R b, by
    rw [map_sub, map_toKZero, map_toKZero]⟩

/-- In the description of `K₀` as the group completion of the monoid `V` of idempotent matrices,
`K₀(f)` is the group completion of `V(f)`. -/
theorem map_comp_kZeroEquiv (f : R →+* S) :
    (map f).comp (IdempotentMonoid.kZeroEquiv R).toAddMonoidHom =
      (IdempotentMonoid.kZeroEquiv S).toAddMonoidHom.comp
        (GrothendieckAddGroup.map (IdempotentMonoid.map f.toNonUnitalRingHom)) := by
  rw [map_eq_splitK0Map, IdempotentMonoid.map_comp_kZeroEquiv]

/-- `K₀(R) → K₀(S)` is injective exactly when the homomorphism of group completions of `V(R)` and
`V(S)` is. -/
theorem map_injective_iff (f : R →+* S) :
    Function.Injective (map f) ↔ Function.Injective
      (GrothendieckAddGroup.map (IdempotentMonoid.map f.toNonUnitalRingHom)) := by
  have h := congrArg DFunLike.coe (map_comp_kZeroEquiv f)
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] at h
  rw [← EquivLike.injective_comp (IdempotentMonoid.kZeroEquiv R), h, EquivLike.comp_injective]

/-- `K₀(R) → K₀(S)` is surjective exactly when the homomorphism of group completions of `V(R)` and
`V(S)` is. -/
theorem map_surjective_iff (f : R →+* S) :
    Function.Surjective (map f) ↔ Function.Surjective
      (GrothendieckAddGroup.map (IdempotentMonoid.map f.toNonUnitalRingHom)) := by
  have h := congrArg DFunLike.coe (map_comp_kZeroEquiv f)
  simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom] at h
  rw [← EquivLike.surjective_comp (IdempotentMonoid.kZeroEquiv R), h, EquivLike.comp_surjective]

end KZero

end TauCeti
