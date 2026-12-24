/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.TestRing
public import TauCeti.Algebra.Homology.Ext.FiniteLerayHirsch
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.Corepresentable
public import TauCeti.Topology.LocallyConstant.DirectSum

import TauCeti.CategoryTheory.Yoneda

/-!
# Leray–Hirsch bases from residue fields

Let `A` be a commutative ring, `g : D ⥤ TestRingOver A` and `F : D ⥤ AddCommGrpCat`. For a test
`A`-algebra `c`, write `ℤ[h_c]` for the free abelian functor on `Hom(c, -)`, and for a prime `P` of
`c` write `κ(P)` for its residue field, again a test `A`-algebra (it is algebraically closed). Let
`LC` be the functor of locally constant `Λ`-valued functions on the prime spectrum, and
`θ i ∈ TotalExt (LC ∘ g, F)`. The coefficients `F` and `Λ` may live in any universe at least that
of the rings of `TestRingOver A`; `ℤ[h_c]` is then `Hom(c, -)` lifted to that universe
(`uliftCoyoneda`). This leaves room for coefficients built from the category of test algebras
itself, which lives one universe higher than its rings.

If the classes of `TotalExt (ℤ[h_c] ∘ g, F)` are *detected at points*, that is the set of primes
`P` at which a class `x` restricts to `0` over `κ(P)` is open and is all of `Spec c` only for
`x = 0`, then `θ` is a Leray–Hirsch basis at `ℤ[h_c]` as soon as it is one at `ℤ[h_κ(P)]` for
every prime `P`, in particular if it is one at every test under `c` that is a field. The
coefficients of a class found at the residue fields form locally constant functions on `Spec c`,
and the difference with the class they define vanishes at every point.

## Main results

* `TauCeti.TestRingOver.lerayHirsch_bijective_of_forall_residueField`: Leray–Hirsch bases pass
  from the residue fields of a test to the test.
* `TauCeti.TestRingOver.lerayHirsch_bijective_of_forall_isField`: the same, assuming a basis at
  every test under it that is a field.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean`
  (`New.Variety.isLerayHirschBasis_of_forall_isField`). Adapted to `TotalExt` classes, an
  arbitrary coefficient group `Λ`, and test algebras over an arbitrary ring `A`.
-/

public section

open CategoryTheory Abelian Opposite DirectSum

universe t t' u v w u' v' uI

namespace TauCeti.TestRingOver

variable {A : Type u} [CommRing A]

section LerayHirsch

variable {D : Type u'} [Category.{v'} D] (g : D ⥤ TestRingOver.{v} A)
  (F : D ⥤ AddCommGrpCat.{max v w}) {Λ : Type w} [AddCommGroup Λ]
  [HasExt.{t} (TestRingOver.{v} A ⥤ AddCommGrpCat.{max v w})]
  [HasExt.{t'} (D ⥤ AddCommGrpCat.{max v w})] {I : Type uI}
  (θ : I → TotalExt.{t'} (g ⋙ locallyConstant Λ) F)

/-- `ℤ[h_c]`, the free abelian functor on `Hom(c, -)`. -/
local notation "ℤh[" c "]" => uliftCoyoneda.obj (op c) ⋙ AddCommGrpCat.free

/-- Restriction `ℤ[h_{κ(P)}] ⟶ ℤ[h_c]` along `c ⟶ κ(P)`. -/
local notation "ρ[" c ", " P "]" =>
  Functor.whiskerRight (uliftCoyoneda.map (Quiver.Hom.op (toResidueField c P)))
    AddCommGrpCat.free

omit [HasExt.{t} (TestRingOver.{v} A ⥤ AddCommGrpCat.{max v w})] in
/-- Restriction to the residue fields, read on a total class through its components. -/
private theorem comp_mk₀_eq_zero_iff {c : TestRingOver.{v} A} (P : PrimeSpectrum c.obj)
    (x : TotalExt.{t'} (g ⋙ ℤh[c]) F) :
    TotalExt.comp (TotalExt.mk₀ (Functor.whiskerLeft g ρ[c, P])) x = 0 ↔
      ∀ n, (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp (x n) (zero_add n) = 0 := by
  rw [TotalExt.mk₀_comp, DFinsupp.ext_iff]
  -- The degree-`n` component of `TotalExt.comp` is `Ext.comp` by definition.
  rfl

/-- The Leray–Hirsch map of `θ` at `ℤ[h_c]`, precomposed with the Yoneda isomorphisms
`LC(c) ≃ TotalExt (ℤ[h_c], LC)`. -/
private noncomputable def lhLC (c : TestRingOver.{v} A) :
    (⨁ _ : I, LocallyConstant (PrimeSpectrum c.obj) Λ) →+ TotalExt.{t'} (g ⋙ ℤh[c]) F :=
  (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[c]).comp
    (DirectSum.map fun _ ↦
      ((Functor.CorepresentableBy.uliftCoyoneda.{w} c).totalExtAddEquiv.{t}
        (locallyConstant Λ)).toAddMonoidHom)

/-- `lhLC` is bijective exactly when the Leray–Hirsch map at `ℤ[h_c]` is. -/
private theorem lhLC_bijective_iff (c : TestRingOver.{v} A) :
    Function.Bijective (lhLC.{t} g F θ c) ↔
      Function.Bijective (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[c]) :=
  Function.Bijective.of_comp_iff _ ⟨(DirectSum.map_injective _).mpr fun _ ↦ AddEquiv.injective _,
    (DirectSum.map_surjective _).mpr fun _ ↦ AddEquiv.surjective _⟩

/-- Restricted to `κ(P)`, the image of a family of locally constant functions is the image of
the constant functions with its values at `P`. -/
private theorem comp_mk₀_lhLC (c : TestRingOver.{v} A)
    (m : ⨁ _ : I, LocallyConstant (PrimeSpectrum c.obj) Λ) (P : PrimeSpectrum c.obj) :
    TotalExt.comp (TotalExt.mk₀ (Functor.whiskerLeft g ρ[c, P])) (lhLC.{t} g F θ c m) =
      lhLC.{t} g F θ (residueField c P) (DirectSum.map (fun _ ↦ LocallyConstant.constAddMonoidHom)
        (DirectSum.map (fun _ ↦
          FunLike.evalAddMonoidHom (LocallyConstant (PrimeSpectrum c.obj) Λ) P) m)) := by
  have h := congrArg (· (DirectSum.map (fun _ ↦
    ((Functor.CorepresentableBy.uliftCoyoneda.{w} c).totalExtAddEquiv.{t}
      (locallyConstant Λ)).toAddMonoidHom) m))
    (TotalExt.lerayHirsch_comp_mk₀ ((Functor.whiskeringLeft D _ _).obj g) θ ρ[c, P])
  simp only [AddMonoidHom.comp_apply] at h
  refine h.symm.trans ?_
  rw [lhLC, AddMonoidHom.comp_apply]
  congr 1
  refine DFinsupp.ext fun i ↦ ?_
  simp only [DirectSum.map_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [(Functor.CorepresentableBy.uliftCoyoneda.{w} c).mk₀_comp_totalExtAddEquiv _
    (Functor.CorepresentableBy.uliftCoyoneda.{w} _)]
  congr 1
  simp only [Functor.CorepresentableBy.uliftCoyoneda_homEquiv_apply,
    Functor.CorepresentableBy.uliftCoyoneda_homEquiv_symm_apply]
  -- the remaining morphism is the image of `𝟙` under `uliftCoyoneda.map`, that is
  -- `c.toResidueField P ≫ 𝟙 _`, which `locallyConstant_map_toResidueField` accepts by definition
  exact locallyConstant_map_toResidueField Λ c P (m i)

omit [HasExt.{t} (TestRingOver.{v} A ⥤ AddCommGrpCat.{max v w})] in
/-- If restriction to the residue fields has open zero sets on `Extⁿ` for every `n`, it has open
zero sets on total classes. -/
private theorem isOpen_setOf_comp_mk₀_eq_zero {c : TestRingOver.{v} A}
    (h_open : ∀ (n : ℕ) (x : Ext.{t'} (g ⋙ ℤh[c]) F n), IsOpen {P : PrimeSpectrum c.obj |
      (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp x (zero_add n) = 0})
    (y : TotalExt.{t'} (g ⋙ ℤh[c]) F) : IsOpen {P : PrimeSpectrum c.obj |
      TotalExt.comp (TotalExt.mk₀ (Functor.whiskerLeft g ρ[c, P])) y = 0} := by
  classical
  have : {P | TotalExt.comp (TotalExt.mk₀ (Functor.whiskerLeft g ρ[c, P])) y = 0} =
      ⋂ n ∈ DFinsupp.support y,
        {P | (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp (y n) (zero_add n) = 0} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, comp_mk₀_eq_zero_iff, DFinsupp.mem_support_iff]
    exact ⟨fun h n _ ↦ h n, fun h n ↦ (eq_or_ne (y n) 0).elim (fun hn ↦ by simp [hn]) (h n)⟩
  exact this ▸ isOpen_biInter_finset fun n _ ↦ h_open n (y n)

/-- **Leray–Hirsch bases from residue fields**. Let `c` be a test whose classes are detected at
points: for `x ∈ Extⁿ(ℤ[h_c] ∘ g, F)`, the set of primes `P` of `c` at which `x` restricts to `0`
over `κ(P)` is open (`h_open`), and is all of `Spec c` only for `x = 0` (`h_zero`). If `θ` is a
Leray–Hirsch basis at `ℤ[h_κ(P)]` for every prime `P` of `c`, then it is one at `ℤ[h_c]`. -/
theorem lerayHirsch_bijective_of_forall_residueField (c : TestRingOver.{v} A)
    (h_open : ∀ (n : ℕ) (x : Ext.{t'} (g ⋙ ℤh[c]) F n), IsOpen {P : PrimeSpectrum c.obj |
      (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp x (zero_add n) = 0})
    (h_zero : ∀ (n : ℕ) (x : Ext.{t'} (g ⋙ ℤh[c]) F n), (∀ P : PrimeSpectrum c.obj,
      (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp x (zero_add n) = 0) → x = 0)
    (h_res : ∀ P : PrimeSpectrum c.obj, Function.Bijective
      (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[residueField c P])) :
    Function.Bijective (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[c]) := by
  let E (P : PrimeSpectrum c.obj) := (lhLC.{t} g F θ (residueField c P)).comp
    (DirectSum.map fun _ ↦ LocallyConstant.constAddMonoidHom)
  have hE (P : PrimeSpectrum c.obj) : Function.Bijective (E P) :=
    ((lhLC_bijective_iff g F θ _).mpr (h_res P)).comp
      ⟨(DirectSum.map_injective _).mpr fun _ a b hab ↦ by
          simpa using LocallyConstant.congr_fun hab default,
        (DirectSum.map_surjective _).mpr fun _ f ↦
          ⟨f default, LocallyConstant.ext fun Q ↦ by simp [Subsingleton.elim Q default]⟩⟩
  rw [← lhLC_bijective_iff]
  exact LocallyConstant.bijective_of_forall_bijective _
    (fun P ↦ TotalExt.comp (Z := F) (TotalExt.mk₀ (Functor.whiskerLeft g ρ[c, P]))) E hE
    (comp_mk₀_lhLC g F θ c) (isOpen_setOf_comp_mk₀_eq_zero g F h_open)
    fun y hy ↦ DFinsupp.ext fun n ↦ h_zero n (y n) fun P ↦
      (comp_mk₀_eq_zero_iff g F P y).mp (hy P) n

/-- **Leray–Hirsch bases from fields**. If the classes over a test `c` are detected at points, and
`θ` is a Leray–Hirsch basis at `ℤ[h_k]` for every test `k` under `c` that is a field, then it is
one at `ℤ[h_c]`. -/
theorem lerayHirsch_bijective_of_forall_isField (c : TestRingOver.{v} A)
    (h_open : ∀ (n : ℕ) (x : Ext.{t'} (g ⋙ ℤh[c]) F n), IsOpen {P : PrimeSpectrum c.obj |
      (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp x (zero_add n) = 0})
    (h_zero : ∀ (n : ℕ) (x : Ext.{t'} (g ⋙ ℤh[c]) F n), (∀ P : PrimeSpectrum c.obj,
      (Ext.mk₀ (Functor.whiskerLeft g ρ[c, P])).comp x (zero_add n) = 0) → x = 0)
    (h_field : ∀ k : TestRingOver.{v} A, (c ⟶ k) → IsField k.obj →
      Function.Bijective (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[k])) :
    Function.Bijective (TotalExt.lerayHirsch ((Functor.whiskeringLeft D _ _).obj g) θ ℤh[c]) :=
  lerayHirsch_bijective_of_forall_residueField.{t} g F θ c h_open h_zero fun P ↦
    h_field _ (toResidueField c P) (Field.toIsField _)

end LerayHirsch

end TauCeti.TestRingOver
