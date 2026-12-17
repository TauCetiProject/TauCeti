/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.DenseReplacement.Basic
public import TauCeti.AlgebraicGeometry.Compactification.Strict
public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.AlgebraicGeometry.Limits.Sigma
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Scheme.LocallyConstant

/-!
# Splitting a compactification along a locally constant function

Let `C` be a compactification of `f : X ⟶ S` and let `φ : LocallyConstant X ι` take values in a
finite type. The fibres of `φ` are open and closed subschemes of `X`, and `X` is their coproduct
(`LocallyConstant.isIso_sigmaDesc_fiberClopens`). Sending the fibre `φ⁻¹(i)` into the `i`-th copy
of `C.Xbar` by `C.j` gives a compactification `C.split φ` of `f` with ambient scheme
`∐_{i : ι} C.Xbar` and a fold map to `C`. The index of the copy containing a point
(`TauCeti.AlgebraicGeometry.sigmaIndex`) is a locally constant function on `∐_{i : ι} C.Xbar` that
extends `φ` (`TauCeti.Compactification.sigmaIndex_splitJ`).

The dense replacement of `C.split φ` is the disjoint union of the scheme-theoretic closures of the
fibres of `φ` in `C.Xbar`, and `φ` extends to a locally constant function on its ambient scheme.
The dense-replacement map followed by the fold map is strict, because its source is dense
(`TauCeti.Compactification.strict_of_isDominant`).

Boxer–Pilloni prove that the compactifications to which a vector bundle extends are cofinal
(Lemma 2.1.6) by blowing up a Fitting ideal of a coherent extension of the bundle (Stacks,
Lemma 31.36.3). That lemma needs the open to be scheme-theoretically dense and the bundle to have
constant rank on it, and their proof arranges neither: compactifications need not be dense, and the
rank of a bundle need not be constant. Splitting along the rank is an additional step that
completes their proof: the bundle has constant rank on the dense interior of each piece of the new
ambient scheme. The extension of the bundle to a finitely presented module, the blowup and the
cofinality are in `TauCeti.AlgebraicGeometry.Compactification.VectorBundle`.

## Main definitions

* `TauCeti.Compactification.splitJ`: the open immersion of `X` into `∐_{i : ι} C.Xbar` sending the
  fibre `φ⁻¹(i)` into the `i`-th copy of `C.Xbar` by `C.j`.
* `TauCeti.Compactification.split`: the splitting of a compactification along a locally constant
  function with values in a finite type.
* `TauCeti.Compactification.splitFold`: its fold map to the original compactification.

## Main results

* `TauCeti.Compactification.exists_strict_extend_locallyConstant`: a locally constant function
  with finitely many values extends to the ambient scheme of a dense compactification with a
  strict map to `C`.
* `TauCeti.Compactification.exists_strict_extend_rank`: the rank of a finite locally free sheaf
  on a quasi-compact scheme extends in the same way.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, Lemma 2.1.6 and its
  proof.
* The Stacks Project, Lemma 31.36.3 (tag 0ESN). The splitting arranges its dense open of constant
  rank; the lemma also needs a finitely presented module.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace TauCeti

variable {X S : Scheme.{u}} {f : X ⟶ S}

namespace Compactification

section Small

variable {ι : Type*} [Small.{u} ι] (C : Compactification f) (φ : LocallyConstant X ι)

/-- The open immersion of `X` into `∐_{i : ι} C.Xbar` that sends the fibre `φ⁻¹(i)` into the
`i`-th copy of `C.Xbar` by `C.j`. -/
def splitJ : X ⟶ ∐ fun _ : ι ↦ C.Xbar :=
  inv (Sigma.desc fun i ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens) ≫
    Limits.Sigma.map fun i ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫ C.j

/-- On the fibre `φ⁻¹(i)`, the map `C.splitJ φ` is `C.j` followed by the `i`-th coprojection. -/
@[reassoc (attr := simp)]
theorem ι_splitJ (i : ι) :
    Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫ C.splitJ φ =
      Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫ C.j ≫ Sigma.ι (fun _ : ι ↦ C.Xbar) i := by
  have h : Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫
      inv (Sigma.desc fun i ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens) =
        Sigma.ι (fun i ↦ Scheme.Opens.toScheme (φ.fiberClopens i).toOpens) i := by
    rw [IsIso.comp_inv_eq, Sigma.ι_comp_desc]
  rw [splitJ, reassoc_of% h, Sigma.ι_map, Category.assoc]

/-- Folding the copies of `C.Xbar` together turns `C.splitJ φ` into `C.j`. -/
@[reassoc (attr := simp)]
theorem splitJ_sigmaDesc : C.splitJ φ ≫ Sigma.desc (fun _ ↦ 𝟙 C.Xbar) = C.j := by
  rw [splitJ, Category.assoc, IsIso.inv_comp_eq]
  ext i : 1
  simp

/-- The map `C.splitJ φ` sends a point `x` of `X` into the copy of `C.Xbar` indexed by `φ x`. -/
@[simp]
theorem sigmaIndex_splitJ (x : X) :
    AlgebraicGeometry.sigmaIndex (fun _ : ι ↦ C.Xbar) (C.splitJ φ x) = φ x := by
  generalize hi : φ x = i
  obtain ⟨y, rfl⟩ : x ∈ Set.range (Scheme.Opens.ι (φ.fiberClopens i).toOpens) := by
    rw [Scheme.Opens.range_ι]
    exact LocallyConstant.mem_fiberClopens.2 hi
  rw [← Scheme.Hom.comp_apply, ι_splitJ, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact AlgebraicGeometry.sigmaIndex_ι _ _ _

/-- The map `C.splitJ φ` is an open immersion: on each fibre of `φ` it is `C.j` followed by a
coprojection. -/
instance : IsOpenImmersion (C.splitJ φ) := by
  have : IsOpenImmersion
      (Limits.Sigma.map fun i ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫ C.j) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff _ @IsOpenImmersion).2 fun _ ↦ inferInstance
  rw [splitJ]
  infer_instance

/-- The map `C.splitJ φ` is quasi-compact: on each fibre of `φ`, which is closed, it is `C.j`
followed by a coprojection. -/
instance : QuasiCompact (C.splitJ φ) := by
  have (i : ι) : IsClosedImmersion (Scheme.Opens.ι (φ.fiberClopens i).toOpens) :=
    (Scheme.Opens.isClosedImmersion_ι_iff _).mpr (φ.fiberClopens i).isClosed
  have : QuasiCompact
      (Limits.Sigma.map fun i ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens ≫ C.j) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff _ @QuasiCompact).2 fun _ ↦ inferInstance
  rw [splitJ]
  infer_instance

end Small

section Finite

variable {ι : Type*} [Finite ι] (C : Compactification f) (φ : LocallyConstant X ι)

/-- The **splitting** of a compactification `C` along a locally constant function `φ` with values
in a finite type: the ambient scheme is `∐_{i : ι} C.Xbar`, the fibre `φ⁻¹(i)` maps into the
`i`-th copy by `C.j`, and the proper map is the fold map followed by `C.p`. -/
-- Exposure and implicit reducibility let the projection formulas below state its ambient scheme
-- and maps as the coproduct and its maps.
@[expose, implicit_reducible]
def split : Compactification f :=
  have : IsFinite (Sigma.desc fun _ : ι ↦ 𝟙 C.Xbar) :=
    TauCeti.IsFinite.sigmaDesc fun _ ↦ inferInstance
  ofHom (C.splitJ φ) (Sigma.desc (fun _ ↦ 𝟙 C.Xbar) ≫ C.p)
    (by rw [splitJ_sigmaDesc_assoc]; exact C.obj.ι_π)

@[simp]
theorem split_Xbar : (C.split φ).Xbar = ∐ fun _ : ι ↦ C.Xbar :=
  (rfl)

@[simp]
theorem split_j : (C.split φ).j = C.splitJ φ :=
  (rfl)

@[simp]
theorem split_p : (C.split φ).p = Sigma.desc (fun _ ↦ 𝟙 C.Xbar) ≫ C.p :=
  (rfl)

/-- The fold map from the splitting of `C` along `φ` to `C`. -/
def splitFold : C.split φ ⟶ C :=
  ObjectProperty.homMk
    { h := Sigma.desc fun _ ↦ 𝟙 C.Xbar
      ι_h := C.splitJ_sigmaDesc φ }

@[simp]
theorem splitFold_hom_h : (C.splitFold φ).hom.h = Sigma.desc fun _ ↦ 𝟙 C.Xbar :=
  (rfl)

end Finite

/-- **Locally constant functions extend to a dense strict refinement.** Let `C` be a
compactification of `f : X ⟶ S` and `φ` a locally constant function on `X` with finitely many
values. Then some dense compactification `D` of `f` has a strict map to `C` and a locally constant
function on its ambient scheme extending `φ`. One can take for `D` the dense replacement of the
splitting of `C` along `φ`, whose ambient scheme is the disjoint union of the scheme-theoretic
closures of the fibres of `φ` in `C.Xbar`. -/
theorem exists_strict_extend_locallyConstant {κ : Type*} (C : Compactification f)
    (φ : LocallyConstant X κ) (hφ : (Set.range φ).Finite) :
    ∃ (D : DenseCompactification f) (h : D.obj ⟶ C) (ψ : LocallyConstant D.obj.Xbar κ),
      strict f h ∧ ∀ x, ψ (D.obj.j x) = φ x := by
  have : Finite (Set.range φ) := hφ.to_subtype
  let φ' : LocallyConstant X (Set.range φ) :=
    LocallyConstant.desc _ φ Set.rangeFactorization_eq Subtype.val_injective
  refine ⟨denseReplacement (C.split φ'), denseReplacementMap _ ≫ C.splitFold φ',
    ((AlgebraicGeometry.sigmaIndex fun _ : Set.range φ ↦ C.Xbar).comap
      ⟨_, (denseReplacementMap (C.split φ')).hom.h.continuous⟩).map Subtype.val,
    strict_of_isDominant _, fun x ↦ ?_⟩
  simp only [LocallyConstant.map_apply, LocallyConstant.coe_comap, ContinuousMap.coe_mk,
    Function.comp_apply]
  rw [← Scheme.Hom.comp_apply, (denseReplacementMap (C.split φ')).hom.ι_h]
  exact congrArg Subtype.val (C.sigmaIndex_splitJ φ' x)

/-- **Splitting a compactification by the rank of a vector bundle.** Let `E` be a finite locally
free sheaf on a quasi-compact scheme `X` and `C` a compactification of `f : X ⟶ S`. Then some
dense compactification `D` of `f` has a strict map to `C` and a locally constant function `ρ` on
its ambient scheme extending the rank of `E`. The interior of each open and closed piece `ρ⁻¹(r)`
is the locus where `E` has rank `r`, which is scheme-theoretically dense in it because `D` is
dense. -/
theorem exists_strict_extend_rank [CompactSpace X] (C : Compactification f)
    (E : AlgebraicGeometry.FiniteLocallyFreeSheaf X) :
    ∃ (D : DenseCompactification f) (h : D.obj ⟶ C) (ρ : LocallyConstant D.obj.Xbar ℕ),
      strict f h ∧ ∀ x, ρ (D.obj.j x) = E.rank x :=
  exists_strict_extend_locallyConstant C E.rank E.rank.range_finite

end Compactification

end TauCeti
