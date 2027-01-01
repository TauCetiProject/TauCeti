/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Endomorphism.FixedPoints
public import TauCeti.Algebra.Homology.HomologicalComplex.Colimits
public import TauCeti.CategoryTheory.Endofunctor.Identity
public import TauCeti.CategoryTheory.Endomorphism.IterateColimit
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Group.Semiconj
import TauCeti.CategoryTheory.Endomorphism.Power.Basic

/-!
# Inverting an element in a complex with a semilinear endomorphism

Let `B` be a commutative ring with an endomorphism `σ`, let `M` be a `B`-module (or a complex of
`B`-modules) with a `σ`-semilinear endomorphism `φ`, and let `t ∈ B` be such that `σ(t)` becomes a
unit in `B[1/t]`. By `IsLocalization.Away.algebraMap_isUnit_iff` this means that `σ(t)` divides a
power of `t`: `σ(t) w = tᵏ` for some `w ∈ B` and `k : ℕ`, for instance `w = 1` and `k = p` when
`σ(t) = tᵖ`. Then `φ` extends uniquely to a `σ`-semilinear endomorphism of
`M[1/t] = M ⊗_B B[1/t]`, given by `t⁻ⁿ x ↦ σ(t)⁻ⁿ φ(x) = t⁻ᵏⁿ wⁿ φ(x)`. The derived Frobenius fixed
points `(M[1/t])^{φ=1}` are the fixed points of this extension.

We work with an object `M` of a category with an endomorphism `φ`, as an algebra of the identity
functor, together with endomorphisms `t` and `w` of `M` (the actions of `t, w ∈ B`) which commute,
and satisfy `w ∘ φ ∘ t = tᵏ ∘ φ` in `End M`: this is the combination of the semilinearity
`φ ∘ t = σ(t) ∘ φ` with `w σ(t) = tᵏ` which the construction uses. The object `M[1/t]` is the
colimit `CategoryTheory.End.iterateColimit t` of `M --t--> M --t--> ⋯`, and its endomorphism
`CategoryTheory.Endofunctor.Algebra.invertStr` sends `t⁻ⁿ x` to `t⁻ᵏⁿ wⁿ φ(x)`. It is
characterized as the unique endomorphism of `M[1/t]` extending `φ` along `M ⟶ M[1/t]` and
satisfying the same relation `w ∘ φ ∘ t = tᵏ ∘ φ` for the induced actions of `t` and `w`
(`CategoryTheory.Endofunctor.Algebra.eq_invertStr_iff`). Maps commuting with `φ`, `t` and `w` induce
maps of the inversions (`CategoryTheory.Endofunctor.Algebra.invertMap`).

For complexes in an abelian category whose sequential colimits are exact, such as modules over a
ring, inverting `t` preserves equivariant quasi-isomorphisms, so it induces isomorphisms of derived
fixed points (`CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_invertMap`). If `t`
already acts by a quasi-isomorphism, inverting it does not change the derived fixed points
(`CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_toInvert`), and if `t` is
nilpotent, for instance `t = 0`, the derived fixed points of `M[1/t]` vanish
(`CategoryTheory.Endofunctor.Algebra.isZero_fixedPoints_invert_of_isNilpotent`).

## Main definitions

* `CategoryTheory.Endofunctor.Algebra.invertStr`: the extension of `φ` to `M[1/t]`.
* `CategoryTheory.Endofunctor.Algebra.invert`: `M[1/t]` with this endomorphism.
* `CategoryTheory.Endofunctor.Algebra.toInvert`: the equivariant map `M ⟶ M[1/t]`.
* `CategoryTheory.Endofunctor.Algebra.invertMap`: the map `M[1/t] ⟶ N[1/t]` induced by an
  equivariant map commuting with the actions of `t` and `w`.

## Main results

* `CategoryTheory.Endofunctor.Algebra.eq_invertStr_iff`: uniqueness of the extension.
* `CategoryTheory.Endofunctor.Algebra.quasiIso_invertMap_f` and
  `CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_invertMap`: inverting `t`
  preserves equivariant quasi-isomorphisms, and hence isomorphisms of derived fixed points.
* `CategoryTheory.Endofunctor.Algebra.isIso_fixedPointsFunctor_map_toInvert`: if `t` is a
  quasi-isomorphism then `M^{φ=1} ⟶ (M[1/t])^{φ=1}` is an isomorphism.
* `CategoryTheory.Endofunctor.Algebra.isZero_fixedPoints_invert_of_isNilpotent`: if `t` is
  nilpotent then `(M[1/t])^{φ=1} = 0`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, §9, Lemma 9.2.
-/

public section

noncomputable section

universe w₁ v u

open CategoryTheory Limits

namespace CategoryTheory.Endofunctor.Algebra

section Invert

variable {D : Type*} [Category* D] (M : Algebra (𝟭 D)) {t w : End M.a} {k : ℕ}

variable [HasColimit t.iterateDiagram]

/-- The extension of the endomorphism `φ` of `M` to `M[1/t]`, given the relation
`w ∘ φ ∘ t = tᵏ ∘ φ` for an endomorphism `w` commuting with `t`: it sends `t⁻ⁿ x` to
`t⁻ᵏⁿ wⁿ φ(x)`. -/
def invertStr (htw : Commute t w) (h : w * (.of M.str : End M.a) * t = t ^ k * .of M.str) :
    End t.iterateColimit :=
  .of <| colimit.desc t.iterateDiagram
    ⟨t.iterateColimit, NatTrans.ofSequence
      (fun n ↦ (w ^ n * .of M.str).asHom ≫ colimit.ι t.iterateDiagram (k * n)) fun n ↦ by
        simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
        rw [← Category.assoc, ← End.mul_asHom, htw.symm.pow_succ_mul_mul_eq_pow_mul_pow_mul h,
          End.mul_asHom, Category.assoc, End.pow_asHom_comp_colimit_ι_mul_succ]
        exact (Category.comp_id _).symm⟩

variable (htw : Commute t w) (h : w * (.of M.str : End M.a) * t = t ^ k * .of M.str)

/-- On the stage `n`, the extension of `φ` to `M[1/t]` is `wⁿ φ` followed by the leg at `k n`:
it sends `t⁻ⁿ x` to `t⁻ᵏⁿ wⁿ φ(x)`. -/
@[reassoc (attr := simp)]
theorem colimit_ι_invertStr_asHom (n : ℕ) :
    colimit.ι t.iterateDiagram n ≫ (M.invertStr htw h).asHom =
      (w ^ n * .of M.str).asHom ≫ colimit.ι t.iterateDiagram (k * n) := by
  simp [invertStr]

/-- The extension of `φ` to `M[1/t]` satisfies the relation `w ∘ φ ∘ t = tᵏ ∘ φ` for the actions of
`t` and `w` on `M[1/t]`. -/
theorem iterateColimitEnd_mul_invertStr_mul :
    t.iterateColimitEnd ⟨w, Set.mem_centralizer_singleton_iff.2 htw⟩ * M.invertStr htw h *
        t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ =
      t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ k *
        M.invertStr htw h := by
  ext : 1
  refine colimit.hom_ext fun n ↦ ?_
  have key : t.asHom ≫ M.str ≫ (w ^ n).asHom ≫ w.asHom = M.str ≫ (w ^ n).asHom ≫ (t ^ k).asHom := by
    have := congrArg End.asHom (htw.symm.pow_succ_mul_mul_eq_pow_mul_pow_mul h n)
    rw [pow_succ'] at this
    simpa only [End.mul_asHom, Category.assoc] using this
  simp only [← map_pow, End.mul_asHom, Category.assoc, End.colimit_ι_iterateColimitEnd_asHom,
    End.colimit_ι_iterateColimitEnd_asHom_assoc, colimit_ι_invertStr_asHom_assoc,
    SubmonoidClass.coe_pow, reassoc_of% key]

/-- For an endomorphism `ψ` of `M[1/t]` satisfying `w ∘ ψ ∘ t = tᵏ ∘ ψ`, the value of `ψ` on the
stage `n` is determined by its value on the stage `0`. -/
private lemma colimit_ι_comp_comp_pow_eq (ψ : End t.iterateColimit)
    (hψ : t.iterateColimitEnd ⟨w, Set.mem_centralizer_singleton_iff.2 htw⟩ * ψ *
        t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ =
      t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ k * ψ) (n : ℕ) :
    colimit.ι t.iterateDiagram n ≫ ψ.asHom ≫
        (t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ (k * n)).asHom =
      colimit.ι t.iterateDiagram 0 ≫ ψ.asHom ≫
        (t.iterateColimitEnd ⟨w, Set.mem_centralizer_singleton_iff.2 htw⟩ ^ n).asHom := by
  have hwt : Commute (⟨w, Set.mem_centralizer_singleton_iff.2 htw⟩ : Submonoid.centralizer {t})
      ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ := Subtype.ext htw.symm.eq
  rw [← End.mul_asHom, ← (hwt.map t.iterateColimitEnd).pow_mul_mul_pow_eq_pow_mul hψ n]
  simp only [← map_pow, End.mul_asHom, End.colimit_ι_iterateColimitEnd_asHom_assoc,
    SubmonoidClass.coe_pow, End.pow_asHom_comp_colimit_ι_eq_colimit_ι_zero_assoc]

/-- The extension of `φ` to `M[1/t]` is unique: it is the only endomorphism `ψ` of `M[1/t]` which
extends `φ` along the leg `M ⟶ M[1/t]` at `0` and satisfies `w ∘ ψ ∘ t = tᵏ ∘ ψ` for the actions
of `t` and `w` on `M[1/t]`. -/
theorem eq_invertStr_iff (ψ : End t.iterateColimit) :
    ψ = M.invertStr htw h ↔
      colimit.ι t.iterateDiagram 0 ≫ ψ.asHom = M.str ≫ colimit.ι t.iterateDiagram 0 ∧
        t.iterateColimitEnd ⟨w, Set.mem_centralizer_singleton_iff.2 htw⟩ * ψ *
            t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ =
          t.iterateColimitEnd ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ k * ψ := by
  refine ⟨fun hψ ↦ hψ ▸ ⟨by simp, M.iterateColimitEnd_mul_invertStr_mul htw h⟩,
    fun ⟨h₀, hψ⟩ ↦ ?_⟩
  ext : 1
  refine colimit.hom_ext fun n ↦ ?_
  -- The action of `tᵏⁿ` on `M[1/t]` is invertible, so it suffices to compare after applying it.
  have : IsIso (t.iterateColimitEnd
      ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ (k * n)).asHom :=
    (isUnit_iff_isIso _).1 ((End.isUnit_iterateColimitEnd_self t).pow _)
  rw [← cancel_mono (t.iterateColimitEnd
      ⟨t, Set.mem_centralizer_singleton_iff.2 (.refl t)⟩ ^ (k * n)).asHom, Category.assoc,
    Category.assoc, colimit_ι_comp_comp_pow_eq M htw ψ hψ,
    colimit_ι_comp_comp_pow_eq M htw _ (M.iterateColimitEnd_mul_invertStr_mul htw h),
    reassoc_of% h₀]
  simp

/-- The inversion `M[1/t]` of `t` in `M`: the colimit of `M --t--> M --t--> ⋯`, with the extension
of `φ` sending `t⁻ⁿ x` to `t⁻ᵏⁿ wⁿ φ(x)`. -/
abbrev invert : Algebra (𝟭 D) :=
  ofEnd t.iterateColimit (M.invertStr htw h)

/-- The equivariant map `M ⟶ M[1/t]`, `x ↦ x / 1`. -/
def toInvert : M ⟶ M.invert htw h where
  f := colimit.ι t.iterateDiagram 0
  h := by simp

/-- The map `M ⟶ M[1/t]` is the leg at `0`. -/
@[simp]
theorem toInvert_f : (M.toInvert htw h).f = colimit.ι t.iterateDiagram 0 :=
  (rfl)

variable {M} {N P : Algebra (𝟭 D)} {t' w' : End N.a} [HasColimit t'.iterateDiagram]
  (htw' : Commute t' w') (h' : w' * (.of N.str : End N.a) * t' = t' ^ k * .of N.str)
  {t'' w'' : End P.a} [HasColimit t''.iterateDiagram]
  (htw'' : Commute t'' w'') (h'' : w'' * (.of P.str : End P.a) * t'' = t'' ^ k * .of P.str)

/-- The equivariant map `M[1/t] ⟶ N[1/t]` induced by an equivariant map `f : M ⟶ N` commuting with
the actions of `t` and `w`: it sends `t⁻ⁿ x` to `t⁻ⁿ f(x)`. -/
def invertMap (f : M ⟶ N) (hft : t.asHom ≫ f.f = f.f ≫ t'.asHom)
    (hfw : w.asHom ≫ f.f = f.f ≫ w'.asHom) : M.invert htw h ⟶ N.invert htw' h' where
  f := colimMap (NatTrans.ofSequence (fun _ ↦ f.f) fun _ ↦ by simpa using hft)
  h := colimit.hom_ext fun n ↦ by
    have key : f.f ≫ N.str ≫ (w' ^ n).asHom = M.str ≫ (w ^ n).asHom ≫ f.f := by
      -- `f.h` is stated with `(𝟭 D).map f.f`, which is `f.f` by definition of the identity functor.
      have hf : f.f ≫ N.str = M.str ≫ f.f := f.h
      rw [reassoc_of% hf, End.pow_asHom_comm_of_comp_eq w' w hfw.symm]
    simp [reassoc_of% key]

variable (f : M ⟶ N) (hft : t.asHom ≫ f.f = f.f ≫ t'.asHom) (hfw : w.asHom ≫ f.f = f.f ≫ w'.asHom)

/-- On the stage `n`, the map induced by `f` on the inversions is `f`. -/
@[reassoc (attr := simp)]
theorem colimit_ι_invertMap_f (n : ℕ) :
    colimit.ι t.iterateDiagram n ≫ (invertMap htw h htw' h' f hft hfw).f =
      f.f ≫ colimit.ι t'.iterateDiagram n := by
  simp [invertMap]

/-- The maps `M ⟶ M[1/t]` are natural. -/
@[reassoc (attr := simp)]
theorem toInvert_comp_invertMap :
    M.toInvert htw h ≫ invertMap htw h htw' h' f hft hfw = f ≫ N.toInvert htw' h' := by
  ext
  simp

@[simp]
theorem invertMap_id :
    invertMap htw h htw h (𝟙 M) (by simp) (by simp) = 𝟙 (M.invert htw h) := by
  ext : 1
  exact colimit.hom_ext fun n ↦ by simp

theorem invertMap_comp (g : N ⟶ P) (hgt : t'.asHom ≫ g.f = g.f ≫ t''.asHom)
    (hgw : w'.asHom ≫ g.f = g.f ≫ w''.asHom) :
    invertMap htw h htw'' h'' (f ≫ g) (by simp [reassoc_of% hft, hgt])
        (by simp [reassoc_of% hfw, hgw]) =
      invertMap htw h htw' h' f hft hfw ≫ invertMap htw' h' htw'' h'' g hgt hgw := by
  ext : 1
  exact colimit.hom_ext fun n ↦ by simp

end Invert

section FixedPoints

variable {C : Type u} [Category.{v} C] [Abelian C] {M N : Algebra (𝟭 (CochainComplex C ℤ))}
  {t w : End M.a} {k : ℕ} (htw : Commute t w)
  (h : w * (.of M.str : End M.a) * t = t ^ k * .of M.str)

section Exact

variable [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]

/-- If `t` acts on `M` by a quasi-isomorphism, then `M ⟶ M[1/t]` is a quasi-isomorphism, in an
abelian category with exact sequential colimits. -/
instance quasiIso_toInvert_f [QuasiIso t.asHom] : QuasiIso (M.toInvert htw h).f :=
  HomologicalComplex.quasiIso_ι_of_isColimit_of_quasiIso_map_succ (colimit.isColimit _) (m := 0)
    fun _ _ ↦ by
      rw [Functor.ofSequence_map_homOfLE_succ]
      infer_instance

variable {t' w' : End N.a} (htw' : Commute t' w')
  (h' : w' * (.of N.str : End N.a) * t' = t' ^ k * .of N.str) (f : M ⟶ N)
  (hft : t.asHom ≫ f.f = f.f ≫ t'.asHom) (hfw : w.asHom ≫ f.f = f.f ≫ w'.asHom)

/-- Inverting `t` preserves equivariant quasi-isomorphisms, in an abelian category with exact
sequential colimits. -/
instance quasiIso_invertMap_f [QuasiIso f.f] : QuasiIso (invertMap htw h htw' h' f hft hfw).f :=
  have : ∀ n, QuasiIso ((NatTrans.ofSequence (F := t.iterateDiagram) (G := t'.iterateDiagram)
      (fun _ ↦ f.f) fun _ ↦ by simpa using hft).app n) := fun _ ↦ ‹QuasiIso f.f›
  HomologicalComplex.quasiIso_colimMap _

variable [HasDerivedCategory.{w₁} C]

/-- If `t` acts on `M` by a quasi-isomorphism, then inverting `t` does not change the derived fixed
points: `M^{φ=1} ⟶ (M[1/t])^{φ=1}` is an isomorphism. -/
theorem isIso_fixedPointsFunctor_map_toInvert [QuasiIso t.asHom] :
    IsIso (TauCeti.fixedPointsFunctor.map (M.toInvert htw h)) :=
  inferInstance

/-- An equivariant quasi-isomorphism commuting with the actions of `t` and `w` induces an
isomorphism `(M[1/t])^{φ=1} ≅ (N[1/t])^{φ=1}` of derived fixed points. -/
theorem isIso_fixedPointsFunctor_map_invertMap [QuasiIso f.f] :
    IsIso (TauCeti.fixedPointsFunctor.map (invertMap htw h htw' h' f hft hfw)) :=
  inferInstance

end Exact

/-- If `t` is nilpotent, for instance `t = 0`, then `M[1/t]` is zero, and so are its derived fixed
points `(M[1/t])^{φ=1}`. -/
theorem isZero_fixedPoints_invert_of_isNilpotent [HasColimit t.iterateDiagram]
    [HasDerivedCategory.{w₁} C] (ht : IsNilpotent t) : IsZero (M.invert htw h).fixedPoints := by
  have hz : IsZero (DerivedCategory.Q.obj (M.invert htw h).a) :=
    DerivedCategory.Q.map_isZero (End.isZero_iterateColimit_of_isNilpotent ht)
  rw [← fixedPointsTriangle_obj₁]
  exact Pretriangulated.Triangle.isZero₁_of_isZero₂₃ _ (fixedPointsTriangle_distinguished _) hz hz

end FixedPoints

/-! The exactness hypotheses hold for complexes of modules over a ring, such as `ℤ/pⁿ`. -/

example (R : Type) [Ring R] : HasExactColimitsOfShape ℕ (ModuleCat.{0} R) :=
  inferInstance


end CategoryTheory.Endofunctor.Algebra
