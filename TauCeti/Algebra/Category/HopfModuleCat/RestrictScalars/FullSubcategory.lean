/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Coinduction
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Restriction of scalars between classes of modules over bialgebras

Let `f : S → H` be a homomorphism of bialgebras over a field `k`, let `P` be a class of `H`-modules,
and let `Q` be a class of `S`-modules that contains the restrictions of the modules in `P`. If both
classes contain the trivial module and are closed under tensor products over `k`, then restriction
`P ⥤ Q` is a monoidal functor. The classes need not be closed under submodules or quotients.

## Main definitions

* `BialgHom.hopfRestriction`: restriction between classes of modules over bialgebras.
* `BialgHom.monoidalHopfRestriction`: its monoidal structure.

## Main results

* `BialgHom.hopfRestriction_eq_lift`: it is the lift to `Q` of restriction for all modules.
* `BialgHom.ε_hopfRestriction_hom`, `BialgHom.η_hopfRestriction_hom`,
  `BialgHom.μ_hopfRestriction_hom`, `BialgHom.δ_hopfRestriction_hom`: the comparisons are those of
  restriction for all modules.
* `BialgHom.μ_hopfRestriction_tmul`, `BialgHom.δ_hopfRestriction_tmul`: the comparisons between
  `Res M ⊗ Res N` and `Res (M ⊗ N)` are the identity on pure tensors.

## References

* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer, 1995, §III.5, for the
  tensor product of modules over a bialgebra.
-/

public section

noncomputable section

namespace BialgHom

open CategoryTheory MonoidalCategory ObjectProperty TauCeti TauCeti.BialgebraModule

universe u v w

variable {k : Type u} [Field k]

variable {S : Type v} {H : Type w} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H)

variable {P : ObjectProperty (HopfModuleCat k H)} {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))

/-- Restriction of scalars along a homomorphism `f : S → H` of bialgebras, as a functor from the
class `P` to the class `Q`. This is `fullSubcategoryRestrictScalars`, between classes of objects of
`HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfRestriction : P.FullSubcategory ⥤ Q.FullSubcategory :=
  fullSubcategoryRestrictScalars (P := P) (Q := Q) (f : S →+* H) h

/-- Restriction from `P` to `Q` is the lift to `Q` of restriction for all modules, applied to the
modules in `P`. -/
theorem hopfRestriction_eq_lift :
    hopfRestriction f h = Q.lift (P.ι ⋙ HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
      fun M => h M.obj M.property :=
  rfl

variable [P.IsMonoidal] [Q.IsMonoidal]

-- The equality `hopfRestriction_eq_lift` holds by definition. The monoidal structure and the four
-- lemmas on the comparisons use this: they are stated for `hopfRestriction f h`, and given by the
-- monoidal structure `ObjectProperty.monoidalLift` on `Q.lift` and the lemmas about it.

/-- Restriction of scalars along a homomorphism of bialgebras is a monoidal functor between classes
of modules that contain the trivial module and are closed under tensor products. The structure is
the lift of the one for all modules, `HopfModuleCat.restrictScalarsMonoidal`. -/
@[no_expose]
instance monoidalHopfRestriction : (hopfRestriction f h).Monoidal :=
  Q.monoidalLift (P.ι ⋙ HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The unit comparison of restriction from `P` to `Q` is that of restriction for all modules. -/
@[simp]
theorem ε_hopfRestriction_hom : (Functor.LaxMonoidal.ε (hopfRestriction f h)).hom =
    Functor.LaxMonoidal.ε (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) :=
  Q.lift_ι_comp_ε_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The inverse unit comparison of restriction from `P` to `Q` is that of restriction for all
modules. -/
@[simp]
theorem η_hopfRestriction_hom : (Functor.OplaxMonoidal.η (hopfRestriction f h)).hom =
    Functor.OplaxMonoidal.η (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) :=
  Q.lift_ι_comp_η_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The tensor comparison of restriction from `P` to `Q` is that of restriction for all modules. -/
@[simp]
theorem μ_hopfRestriction_hom (M N : P.FullSubcategory) :
    (Functor.LaxMonoidal.μ (hopfRestriction f h) M N).hom =
      Functor.LaxMonoidal.μ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj :=
  Q.lift_ι_comp_μ_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    (fun M => h M.obj M.property) M N

/-- The inverse tensor comparison of restriction from `P` to `Q` is that of restriction for all
modules. -/
@[simp]
theorem δ_hopfRestriction_hom (M N : P.FullSubcategory) :
    (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom =
      Functor.OplaxMonoidal.δ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj :=
  Q.lift_ι_comp_δ_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    (fun M => h M.obj M.property) M N

-- The next two lemmas are not `simp` lemmas: `simp` unfolds `(hopfRestriction f h).obj M` in the
-- implicit types on the left-hand side, so they are not in simp normal form.
/-- The comparison `Res M ⊗ Res N → Res (M ⊗ N)` is the identity on pure tensors. -/
theorem μ_hopfRestriction_tmul (M N : P.FullSubcategory) (m : M.obj) (n : N.obj) :
    (Functor.LaxMonoidal.μ (hopfRestriction f h) M N).hom.hom
      (tmul k S (M := ((hopfRestriction f h).obj M).obj) (N := ((hopfRestriction f h).obj N).obj)
        m n) = tmul k H m n := by
  rw [μ_hopfRestriction_hom]
  -- The casts between a module and its restriction are along an equality that holds by definition.
  exact (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) (M.obj ⊗ N.obj) _).symm.trans
    ((HopfModuleCat.restrictScalarsEquiv_μ_tmul f M.obj N.obj m n).trans
      (congrArg₂ (tmul k H) (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) M.obj m)
        (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) N.obj n)))

/-- The comparison `Res (M ⊗ N) → Res M ⊗ Res N` is the identity on pure tensors. -/
theorem δ_hopfRestriction_tmul (M N : P.FullSubcategory) (m : M.obj) (n : N.obj) :
    (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom.hom (tmul k H m n) =
      tmul k S (M := ((hopfRestriction f h).obj M).obj) (N := ((hopfRestriction f h).obj N).obj)
        m n := by
  rw [δ_hopfRestriction_hom]
  have e := HopfModuleCat.δ_restrictScalarsEquiv_symm_tmul f M.obj N.obj m n
  -- As above, the casts are along an equality that holds by definition.
  simp only [HopfModuleCat.restrictScalarsEquiv_symm_apply] at e
  exact e

end BialgHom
