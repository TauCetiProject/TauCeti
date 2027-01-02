/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.RingTheory.Finiteness.Prod
public import TauCeti.Algebra.Lie.Solvable.Basic
public import TauCeti.Algebra.Lie.Subalgebra.Normalizer
import TauCeti.LinearAlgebra.Projection.ProdEquiv
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Recognising a semidirect sum from an ideal and a complementary subalgebra

Mathlib's `LieAlgebra.SemiDirectSum K L ψ`, written `K ⋊⁅ψ⁆ L`, is the *external* semidirect sum
of two Lie algebras twisted by a Lie homomorphism `ψ : L →ₗ⁅R⁆ LieDerivation R K K`.  A Lie
algebra `L` is presented *internally* as a semidirect sum by an ideal `S`, a Lie subalgebra `H`,
and the requirement that the two underlying submodules be complementary.  This file connects the
two descriptions.

The twisting homomorphism is the adjoint action.  An ideal `S` of `L` is stable under `⁅x, -⁆` for
every `x : L`, and the Jacobi identity says exactly that the resulting endomorphism of `S` is a Lie
derivation; the assignment is itself a homomorphism of Lie algebras, so it gives
`LieIdeal.ad S : L →ₗ⁅R⁆ LieDerivation R S S`.  Restricting it along the inclusion of a
Lie subalgebra `H` produces the `ψ` that a semidirect sum needs, and when `S` and `H` are
complementary as submodules, `(s, h) ↦ s + h` is an isomorphism `↥S ⋊⁅ψ⁆ ↥H ≃ₗ⁅R⁆ L`.

In the converse direction, an external semidirect sum `K ⋊⁅ψ⁆ L` carries such internal data
tautologically: the kernel of the projection to `L` is an ideal, the range of the inclusion of `L`
is a Lie subalgebra, and the two are complementary.  So neither presentation is more general than
the other, and a theorem may be stated against the external form without loss.

The file also records two closure properties of the external semidirect sum. It is
module-finite when both factors are, by transport along the linear equivalence `toProdl` with the
product, and solvable when both factors are, because it is an extension of `L` by `K`: the range of
`inl` is the kernel of the surjection `projr`.

## Main definitions

* `LieAlgebra.SemiDirectSum.lift`: the homomorphism `(x, y) ↦ f x + g y` out of `K ⋊⁅ψ⁆ L` given by
  compatible homomorphisms `f` and `g` out of the factors.
* `LieIdeal.ad`: the adjoint action of `L` on an ideal `S`, as a Lie homomorphism
  `L →ₗ⁅R⁆ LieDerivation R S S`.  The `ψ` attached to a Lie subalgebra `H` is the composite
  `(LieIdeal.ad S).comp H.incl`.
* `LieIdeal.semiDirectSumHom`: the Lie homomorphism `↥S ⋊⁅ψ⁆ ↥H →ₗ⁅R⁆ L` given by `(s, h) ↦ s + h`.
* `LieIdeal.semiDirectSumEquiv`: that homomorphism as an isomorphism, when the underlying
  submodules of `S` and `H` are complementary.
* `LieDerivation.lineHom`: a single derivation `D`, as the Lie homomorphism `t ↦ t • D` out of the
  one-dimensional abelian Lie algebra `R`. The semidirect sum `L ⋊⁅D.lineHom⁆ R` adjoins `D` to `L`
  as an element `inr 1` whose bracket with `inl x` is `inl (D x)`
  (`LieDerivation.lie_inr_lineHom_one_inl`).

## Main statements

* `LieIdeal.nonempty_lieEquiv_semiDirectSum` and `LieIdeal.exists_lieEquiv_semiDirectSum`:
  **the recognition theorem**, in the `Nonempty (L ≃ₗ⁅R⁆ ↥S ⋊⁅ψ⁆ ↥H)` form that consumers of a
  splitting hypothesis take as input.
* `LieSubalgebra.isCompl_idealOfLeNormalizer_comap_incl`: the ideal
  `LieSubalgebra.idealOfLeNormalizer` of a subalgebra `T'` normalizing `T` is complemented by `H`
  when `T'` is the sum of `T` and a subalgebra `H` disjoint from `T`, the input that the
  recognition isomorphism consumes.
* `LieIdeal.semiDirectSumEquiv_symm_apply_right_eq_zero_iff` and
  `LieIdeal.semiDirectSumEquiv_symm_apply_left_eq_zero_iff`: the recognition isomorphism carries
  `S` and `H` onto the two factors, which is what lets a statement about the left factor be read
  back as a statement about the ideal.
* `LieAlgebra.SemiDirectSum.isCompl_ker_projr_range_inr`: the converse, that an external semidirect
  sum is internally presented by the kernel of `projr` and the range of `inr`, with
  `LieAlgebra.SemiDirectSum.exists_lieEquiv_semiDirectSum_ker_projr` the resulting
  reconstruction.
* `LieIdeal.projection_lie` and `LieIdeal.projectionOnto_lie`: the projection onto the ideal
  along the complementary subalgebra is a map of modules over that subalgebra.
* Instances `Module.Finite R (K ⋊⁅ψ⁆ L)` and `IsSolvable (K ⋊⁅ψ⁆ L)`: an external semidirect
  sum of module-finite, resp. solvable, Lie algebras is module-finite, resp. solvable.

## References

* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton-harris1991],
  Appendix E, §E.2, where Ado's theorem extends a representation of a solvable ideal across a
  complementary subalgebra.
-/

public section

namespace LieAlgebra.SemiDirectSum

variable {R K L A : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
  [LieRing A] [LieAlgebra R A] {ψ : L →ₗ⁅R⁆ LieDerivation R K K}

/-- **The universal property of a semidirect sum**: homomorphisms `f : K →ₗ⁅R⁆ A` and
`g : L →ₗ⁅R⁆ A` with `⁅g y, f x⁆ = f (ψ y x)` combine to the homomorphism
`(x, y) ↦ f x + g y` on `K ⋊⁅ψ⁆ L`. -/
def lift (f : K →ₗ⁅R⁆ A) (g : L →ₗ⁅R⁆ A) (h : ∀ y x, ⁅g y, f x⁆ = f (ψ y x)) :
    (K ⋊⁅ψ⁆ L) →ₗ⁅R⁆ A where
  toLinearMap := (f : K →ₗ[R] A).coprod (g : L →ₗ[R] A) ∘ₗ (toProdl ψ).toLinearMap
  map_lie' {z w} := by
    have h' : ⁅f z.left, g w.right⁆ = -f (ψ w.right z.left) := by rw [← lie_skew, h]
    simp only [lie_eq_mk, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, toProdl_coe, toProd_apply,
      LinearMap.coprod_apply, LieHom.coe_toLinearMap, map_sub, map_add, LieHom.map_lie, lie_add,
      add_lie, h, h']
    abel

@[simp]
theorem lift_apply (f : K →ₗ⁅R⁆ A) (g : L →ₗ⁅R⁆ A) (h : ∀ y x, ⁅g y, f x⁆ = f (ψ y x))
    (z : K ⋊⁅ψ⁆ L) : lift f g h z = f z.left + g z.right :=
  (rfl)

/-- The homomorphism `lift f g h` restricts to `f` on the left factor. -/
@[simp]
theorem lift_comp_inl (f : K →ₗ⁅R⁆ A) (g : L →ₗ⁅R⁆ A) (h : ∀ y x, ⁅g y, f x⁆ = f (ψ y x)) :
    (lift f g h).comp (inl ψ) = f := by
  ext; simp

/-- The homomorphism `lift f g h` restricts to `g` on the right factor. -/
@[simp]
theorem lift_comp_inr (f : K →ₗ⁅R⁆ A) (g : L →ₗ⁅R⁆ A) (h : ∀ y x, ⁅g y, f x⁆ = f (ψ y x)) :
    (lift f g h).comp (inr ψ) = g := by
  ext; simp

/-- A homomorphism out of a semidirect sum is determined by its restrictions to the factors. -/
@[ext high]
theorem lieHom_ext {f g : (K ⋊⁅ψ⁆ L) →ₗ⁅R⁆ A} (hl : f.comp (inl ψ) = g.comp (inl ψ))
    (hr : f.comp (inr ψ) = g.comp (inr ψ)) : f = g := by
  ext z
  have hz : z = inl ψ z.left + inr ψ z.right := by simp
  rw [hz, map_add, map_add]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun hl _) (DFunLike.congr_fun hr _)

end LieAlgebra.SemiDirectSum

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

section Ad

variable (S : LieIdeal R L)

/-- The adjoint action of a Lie algebra on one of its ideals, as a homomorphism into the Lie
algebra of Lie derivations of that ideal.  The ideal is stable under `⁅x, -⁆`, and the Jacobi
identity is both the Leibniz rule for each `⁅x, -⁆` and the statement that `x ↦ ⁅x, -⁆` preserves
brackets. -/
def ad : L →ₗ⁅R⁆ LieDerivation R S S where
  toFun x :=
    { toLinearMap := LieModule.toEnd R L S x
      leibniz' := fun a b => by
        simp only [LieModule.toEnd_apply_apply]
        rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
        abel_nf }
  map_add' x y := by ext a; simp
  map_smul' t x := by ext a; simp
  map_lie' {x y} := by
    ext a
    rw [LieDerivation.commutator_apply]
    simp only [LieDerivation.mk_coe, LieModule.toEnd_apply_apply]
    rw [leibniz_lie]
    abel_nf

@[simp]
theorem ad_apply_apply (x : L) (a : S) : ad S x a = ⁅x, a⁆ := (rfl)

end Ad

section Internal

variable (S : LieIdeal R L) (H : LieSubalgebra R L)

/-- The canonical map from the semidirect sum of an ideal `S` and a Lie subalgebra `H` of `L`,
twisted by the adjoint action of `H` on `S`, back to `L`: it adds the two components.  It is a
homomorphism of Lie algebras because the twist is the adjoint action. -/
def semiDirectSumHom : (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) →ₗ⁅R⁆ L :=
  LieAlgebra.SemiDirectSum.lift S.incl H.incl fun _ _ ↦ by simp

@[simp]
theorem semiDirectSumHom_apply (z : ↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) :
    semiDirectSumHom S H z = (z.left : L) + (z.right : L) := (rfl)

variable {S H}

theorem semiDirectSumHom_injective (h : Disjoint S.toSubmodule H.toSubmodule) :
    Function.Injective (semiDirectSumHom S H) := by
  intro z w hzw
  apply (LieAlgebra.SemiDirectSum.toProdl ((ad S).comp H.incl)).injective
  apply (S.toSubmodule.prodEquivSupOfDisjoint H.toSubmodule h).injective
  apply Subtype.val_injective
  simpa only [Submodule.coe_prodEquivSupOfDisjoint_apply, LieAlgebra.SemiDirectSum.toProdl_coe,
    LieAlgebra.SemiDirectSum.toProd_apply, semiDirectSumHom_apply] using hzw

theorem semiDirectSumHom_surjective (h : Codisjoint S.toSubmodule H.toSubmodule) :
    Function.Surjective (semiDirectSumHom S H) := by
  have hcoprod : Function.Surjective (S.toSubmodule.subtype.coprod H.toSubmodule.subtype) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_coprod, Submodule.range_subtype,
      Submodule.range_subtype]
    exact h.eq_top
  exact hcoprod.comp (LieAlgebra.SemiDirectSum.toProdl ((ad S).comp H.incl)).surjective

theorem semiDirectSumHom_bijective (h : IsCompl S.toSubmodule H.toSubmodule) :
    Function.Bijective (semiDirectSumHom S H) :=
  ⟨semiDirectSumHom_injective h.disjoint, semiDirectSumHom_surjective h.codisjoint⟩

variable (S H)

/-- **Internal recognition of a semidirect sum.**  An ideal `S` and a Lie subalgebra `H` of `L`
whose underlying submodules are complementary exhibit `L` as the semidirect sum of `S` and `H`,
twisted by the adjoint action of `H` on `S`. -/
noncomputable def semiDirectSumEquiv (h : IsCompl S.toSubmodule H.toSubmodule) :
    (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) ≃ₗ⁅R⁆ L :=
  LieEquiv.ofBijective _ (semiDirectSumHom_bijective h)

@[simp]
theorem semiDirectSumEquiv_apply (h : IsCompl S.toSubmodule H.toSubmodule)
    (z : ↥S ⋊⁅(ad S).comp H.incl⁆ ↥H) :
    semiDirectSumEquiv S H h z = (z.left : L) + (z.right : L) :=
  (LieEquiv.ofBijective_apply _ (semiDirectSumHom_bijective h) z).trans
    (semiDirectSumHom_apply S H z)

theorem semiDirectSumEquiv_inl (h : IsCompl S.toSubmodule H.toSubmodule) (s : S) :
    semiDirectSumEquiv S H h (LieAlgebra.SemiDirectSum.inl _ s) = (s : L) := by
  simp

theorem semiDirectSumEquiv_inr (h : IsCompl S.toSubmodule H.toSubmodule) (t : H) :
    semiDirectSumEquiv S H h (LieAlgebra.SemiDirectSum.inr _ t) = (t : L) := by
  simp

@[simp]
theorem semiDirectSumEquiv_symm_coe_left (h : IsCompl S.toSubmodule H.toSubmodule) (s : S) :
    (semiDirectSumEquiv S H h).symm (s : L) = LieAlgebra.SemiDirectSum.inl _ s := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_inl]

@[simp]
theorem semiDirectSumEquiv_symm_coe_right (h : IsCompl S.toSubmodule H.toSubmodule) (t : H) :
    (semiDirectSumEquiv S H h).symm (t : L) = LieAlgebra.SemiDirectSum.inr _ t := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_inr]

theorem semiDirectSumEquiv_symm_of_mem_left (h : IsCompl S.toSubmodule H.toSubmodule) {x : L}
    (hx : x ∈ S) :
    (semiDirectSumEquiv S H h).symm x = LieAlgebra.SemiDirectSum.inl _ ⟨x, hx⟩ :=
  semiDirectSumEquiv_symm_coe_left S H h ⟨x, hx⟩

theorem semiDirectSumEquiv_symm_of_mem_right (h : IsCompl S.toSubmodule H.toSubmodule) {x : L}
    (hx : x ∈ H) :
    (semiDirectSumEquiv S H h).symm x = LieAlgebra.SemiDirectSum.inr _ ⟨x, hx⟩ :=
  semiDirectSumEquiv_symm_coe_right S H h ⟨x, hx⟩

/-- The inverse of the recognition isomorphism is Mathlib's decomposition of an element of `L`
along the complementary pair `S.toSubmodule`, `H.toSubmodule`, read as an element of the
semidirect sum. -/
theorem semiDirectSumEquiv_symm_apply (h : IsCompl S.toSubmodule H.toSubmodule) (x : L) :
    (semiDirectSumEquiv S H h).symm x =
      ⟨((Submodule.prodEquivOfIsCompl _ _ h).symm x).1,
        ((Submodule.prodEquivOfIsCompl _ _ h).symm x).2⟩ := by
  rw [LieEquiv.symm_apply_eq, semiDirectSumEquiv_apply]
  exact ((Submodule.prodEquivOfIsCompl S.toSubmodule H.toSubmodule h).apply_symm_apply x).symm

/-- The recognition isomorphism identifies the ideal `S` with the left factor: an element of `L`
lies in `S` exactly when its preimage has vanishing right component. -/
@[simp]
theorem semiDirectSumEquiv_symm_apply_right_eq_zero_iff (h : IsCompl S.toSubmodule H.toSubmodule)
    {x : L} : ((semiDirectSumEquiv S H h).symm x).right = 0 ↔ x ∈ S := by
  rw [semiDirectSumEquiv_symm_apply]
  exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ h

/-- The recognition isomorphism identifies the Lie subalgebra `H` with the right factor: an element
of `L` lies in `H` exactly when its preimage has vanishing left component. -/
@[simp]
theorem semiDirectSumEquiv_symm_apply_left_eq_zero_iff (h : IsCompl S.toSubmodule H.toSubmodule)
    {x : L} : ((semiDirectSumEquiv S H h).symm x).left = 0 ↔ x ∈ H := by
  rw [semiDirectSumEquiv_symm_apply]
  exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero _ _ h

/-- The recognition theorem in the external form a splitting hypothesis is stated in: an ideal and
a complementary Lie subalgebra make `L` isomorphic to a semidirect sum. -/
theorem nonempty_lieEquiv_semiDirectSum (h : IsCompl S.toSubmodule H.toSubmodule) :
    Nonempty (L ≃ₗ⁅R⁆ (↥S ⋊⁅(ad S).comp H.incl⁆ ↥H)) :=
  ⟨(semiDirectSumEquiv S H h).symm⟩

/-- The recognition theorem with the twisting homomorphism existentially quantified, the form in
which a Levi-style decomposition theorem delivers its conclusion. -/
theorem exists_lieEquiv_semiDirectSum (h : IsCompl S.toSubmodule H.toSubmodule) :
    ∃ ψ : ↥H →ₗ⁅R⁆ LieDerivation R S S, Nonempty (L ≃ₗ⁅R⁆ (↥S ⋊⁅ψ⁆ ↥H)) :=
  ⟨_, nonempty_lieEquiv_semiDirectSum S H h⟩

variable {S H}

/-- The projection of `L` onto an ideal `S` along a complementary Lie subalgebra `H` commutes with
the adjoint action of `H`: it is a map of `H`-modules. -/
theorem projection_lie (h : IsCompl S.toSubmodule H.toSubmodule) (y : H) (x : L) :
    S.toSubmodule.projection H.toSubmodule h ⁅(y : L), x⁆ =
      ⁅(y : L), S.toSubmodule.projection H.toSubmodule h x⁆ := by
  have hS : ⁅(y : L), S.toSubmodule.projection H.toSubmodule h x⁆ ∈ S.toSubmodule :=
    S.lie_mem (Submodule.projection_apply_mem h x)
  have hH : ⁅(y : L), H.toSubmodule.projection S.toSubmodule h.symm x⁆ ∈ H.toSubmodule :=
    H.lie_mem y.property (Submodule.projection_apply_mem h.symm x)
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self h x, lie_add, map_add,
    Submodule.projection_apply_of_mem_left h hS, Submodule.projection_apply_of_mem_right h hH,
    add_zero]

/-- The projection of `L` onto an ideal `S` along a complementary Lie subalgebra `H`, as a map
`L → S`, commutes with the actions of `H`: it is a map of `H`-modules. -/
theorem projectionOnto_lie (h : IsCompl S.toSubmodule H.toSubmodule) (y : H) (x : L) :
    S.toSubmodule.projectionOnto H.toSubmodule h ⁅(y : L), x⁆ =
      (⁅y, S.toSubmodule.projectionOnto H.toSubmodule h x⁆ : S) :=
  Subtype.ext <| by
    simpa only [Submodule.coe_projectionOnto_apply, LieSubalgebra.coe_bracket_of_module,
      LieSubmodule.coe_bracket] using projection_lie h y x

end Internal

end LieIdeal

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

variable {T T' H : LieSubalgebra R L}

/-- If `T'` is the sum of `T` and a Lie subalgebra `H` disjoint from `T`, then the ideal
`T.idealOfLeNormalizer hT'` of `T'` is complemented by `H`, read inside `T'`. -/
theorem isCompl_idealOfLeNormalizer_comap_incl (hT' : T' ≤ T.normalizer)
    (hsup : T.toSubmodule ⊔ H.toSubmodule = T'.toSubmodule)
    (hdisj : Disjoint T.toSubmodule H.toSubmodule) :
    IsCompl (T.idealOfLeNormalizer hT').toSubmodule (H.comap T'.incl).toSubmodule := by
  have hTT' : T.toSubmodule ≤ T'.toSubmodule := hsup ▸ le_sup_left
  have hHT' : H.toSubmodule ≤ T'.toSubmodule := hsup ▸ le_sup_right
  have hI : (T.idealOfLeNormalizer hT').toSubmodule =
      T.toSubmodule.comap T'.toSubmodule.subtype := by
    ext x
    exact mem_idealOfLeNormalizer hT'
  have hH : (H.comap T'.incl).toSubmodule = H.toSubmodule.comap T'.toSubmodule.subtype := by
    ext x
    exact Iff.rfl
  rw [hI, hH]
  refine (Submodule.isCompl_comap_subtype_iff (U := T'.toSubmodule)).2
    ⟨hdisj.mono inf_le_right inf_le_right, ?_⟩
  rw [inf_eq_right.mpr hTT', inf_eq_right.mpr hHT']
  exact hsup.ge

end LieSubalgebra

namespace LieAlgebra.SemiDirectSum

variable {R K L : Type*} [CommRing R] [LieRing K] [LieAlgebra R K] [LieRing L] [LieAlgebra R L]
variable (ψ : L →ₗ⁅R⁆ LieDerivation R K K)

/-- A semidirect sum of module-finite Lie algebras is module-finite. -/
instance [Module.Finite R K] [Module.Finite R L] : Module.Finite R (K ⋊⁅ψ⁆ L) :=
  Module.Finite.equiv (toProdl ψ).symm

/-- A semidirect sum of solvable Lie algebras is solvable. -/
instance [IsSolvable K] [IsSolvable L] : IsSolvable (K ⋊⁅ψ⁆ L) := by
  have hker : IsSolvable (projr ψ).ker := by
    have h : IsSolvable (inl ψ).range := inferInstance
    rwa [IsExtension.exact (i := inl ψ) (p := projr ψ)] at h
  exact isSolvable_of_isSolvable_ker (f := projr ψ) hker inferInstance

/-- The range of the inclusion of the right factor consists of the elements whose left component
vanishes.  This is not a `simp` lemma: Mathlib's `LieHom.mem_range` is already `@[simp]` and
rewrites the left-hand side to `∃ y, inr ψ y = z`. -/
theorem mem_range_inr {z : K ⋊⁅ψ⁆ L} : z ∈ (inr ψ).range ↔ z.left = 0 := by
  rw [LieHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ rfl, fun hz => ⟨z.right, by ext <;> simp [hz]⟩⟩

/-- An element of the semidirect sum lies in the kernel of the projection to `L` exactly when its
`L`-component vanishes. -/
theorem mem_ker_projr {x : K ⋊⁅ψ⁆ L} : x ∈ (projr ψ).ker ↔ x.right = 0 := by
  rw [LieHom.mem_ker, projr_mk]

/-- An external semidirect sum carries the internal data that recognises it: the kernel of the
projection onto the right factor is an ideal, the range of the inclusion of the right factor is a
Lie subalgebra, and their underlying submodules are complementary. -/
theorem isCompl_ker_projr_range_inr :
    IsCompl (LieSubmodule.toSubmodule (projr ψ).ker) (inr ψ).range.toSubmodule := by
  -- both submodules are pulled back from the two coordinate summands of `K × L` along the
  -- underlying linear equivalence, so this is Mathlib's product complement, transported
  have hker : LieSubmodule.toSubmodule (projr ψ).ker =
      Submodule.comap (toProdl ψ : (K ⋊⁅ψ⁆ L) →ₗ[R] K × L)
        (LinearMap.range (LinearMap.inl R K L)) := by
    ext z
    simp
  have hrange : (inr ψ).range.toSubmodule =
      Submodule.comap (toProdl ψ : (K ⋊⁅ψ⁆ L) →ₗ[R] K × L)
        (LinearMap.range (LinearMap.inr R K L)) := by
    ext z
    rw [LieSubalgebra.mem_toSubmodule, mem_range_inr]
    simp
  rw [hker, hrange, LinearMap.range_inl, LinearMap.range_inr]
  exact (Submodule.orderIsoMapComap (toProdl ψ)).symm.isCompl (Submodule.isCompl_fst_snd R K L)

/-- Every external semidirect sum is reconstructed by the internal recognition theorem applied to
the kernel of `projr` and the range of `inr`.  Nothing is lost by stating a splitting hypothesis in
the external form. -/
theorem exists_lieEquiv_semiDirectSum_ker_projr :
    ∃ ψ' : ↥(inr ψ).range →ₗ⁅R⁆ LieDerivation R ↥(projr ψ).ker ↥(projr ψ).ker,
      Nonempty ((K ⋊⁅ψ⁆ L) ≃ₗ⁅R⁆ (↥(projr ψ).ker ⋊⁅ψ'⁆ ↥(inr ψ).range)) :=
  LieIdeal.exists_lieEquiv_semiDirectSum _ _ (isCompl_ker_projr_range_inr ψ)

end LieAlgebra.SemiDirectSum

namespace LieDerivation

-- The ring of scalars is used as a one-dimensional abelian Lie algebra.
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SemiDirectSum

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The derivation `D`, as the Lie homomorphism `t ↦ t • D` out of the one-dimensional abelian Lie
algebra `R`. The semidirect sum `L ⋊⁅D.lineHom⁆ R` adjoins `D` to `L`. -/
def lineHom (D : LieDerivation R L L) : R →ₗ⁅R⁆ LieDerivation R L L where
  toLinearMap := LinearMap.toSpanSingleton R _ D
  map_lie' := fun {a b} ↦ by simp [Ring.lie_def, mul_comm, smul_lie, lie_smul]

/-- `D.lineHom` sends `t` to `t • D`. -/
@[simp]
theorem lineHom_apply (D : LieDerivation R L L) (t : R) : D.lineHom t = t • D :=
  LinearMap.toSpanSingleton_apply R _ D t

/-- In the semidirect sum adjoining `D`, the bracket of the adjoined generator with `x` is `D x`. -/
theorem lie_inr_lineHom_one_inl (D : LieDerivation R L L) (x : L) :
    ⁅inr D.lineHom (1 : R), inl D.lineHom x⁆ = inl D.lineHom (D x) := by
  simp only [inl_eq_mk, inr_eq_mk, lie_eq_mk]
  ext <;> simp [Ring.lie_def]

end LieDerivation
