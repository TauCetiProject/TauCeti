/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.Restriction.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.Functor
public import TauCeti.Algebra.Homology.DG.Twisted.Map

/-!
# Twisted complexes with coefficients restricted along a morphism of DG algebras

Let `f : A → B` be a morphism of differential graded algebras, `m` a twisting cocycle over `A` and
`M` a differential graded right module over `B`. Restricting scalars along `f` makes `M` a module
`f^* M` over `A` (`TauCeti.DGRightModuleCat.restrictScalars`), and pushing `m` forward along `f`
gives a twisting cocycle `f ∘ m` over `B` (`TauCeti.TwistingCocycle.map`). The two twisted
complexes `f^* M ⊗ ⟨P⟩` of `m` and `M ⊗ ⟨P⟩` of `f ∘ m` agree: the isomorphism
`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso` is the identity of the
underlying functions on the generators
(`TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f`),
and it is natural in `M`
(`TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso_hom_naturality`).

This is `TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsIso`, stated for the unbundled
restriction of a module structure, read on the bundled restriction of scalars of a module in
`TauCeti.DGRightModuleCat`, the form in which pulled-back coefficients occur: for DG local systems,
the pullback along a based map `g` is the restriction of scalars along `C_*(Ωg)`
(`TauCeti.DGLocalSystem.pullback`), so a twisted complex over the loop chains of the source with
pulled-back coefficients is the twisted complex of the pushed-forward cocycle over the loop chains
of the target.

A continuation cocycle `ν` over `B` from a cocycle `m₁` with `f ∘ m = m₁` to a twisting cocycle
`mQ` on generators `Q` then induces, for every DG right module `M` over `B`, the **direct map**

`f^* M ⊗ ⟨P⟩ → M ⊗ ⟨Q⟩`, `a ⊗ x ↦ ∑_y a ν(x, y) ⊗ y`

(`TauCeti.ContinuationCocycle.directHom`): read the coefficients in `M` through `m₁`
(`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq`), then apply the continuation map of `ν`.
This is the shape of the map induced on Morse complexes with differential graded coefficients by a
map of manifolds, where `f` is the map of loop chains. The cocycle `m₁` is a variable, with an
equation `m.map f = m₁`, because in practice the image cocycle has a description of its own, for
instance the Barraud–Cornea cocycle of a composite collapse map.

## Main definitions

* `TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso`: the twisted complex of `m`
  with coefficients `f^* M` is the twisted complex of `f ∘ m` with coefficients `M`.
* `TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq`: the same isomorphism onto the twisted
  complex of a cocycle `m₁` with `f ∘ m = m₁`.
* `TauCeti.ContinuationCocycle.directHom`: the direct map of a continuation cocycle.

## Main results

* `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f`,
  `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f`:
  the isomorphism and its inverse are the identity of the underlying functions.
* `TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso_hom_naturality`,
  `TauCeti.TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso_inv_naturality`: they are
  natural in the coefficient module.
* `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f`,
  `TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_inv_f` and
  `TauCeti.TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality`: the same for the
  isomorphism through a given image cocycle.
* `TauCeti.ContinuationCocycle.continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom`: these
  isomorphisms intertwine the continuation maps of a continuation cocycle and of its image.
* `continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_naturality`
  (in `TauCeti.ContinuationCocycle`): a continuation map into a pushed-forward cocycle followed by
  the inverse identification is natural in the coefficient module.
* `continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_f_apply`,
  `quasiIso_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv`, in
  `TauCeti.ContinuationCocycle`: a continuation map followed by these identifications, on the
  underlying functions, and that it is a quasi-isomorphism when the continuation map is.
* `TauCeti.ContinuationCocycle.twistedCochainComplexXEquiv_directHom_f`: the formula for the direct
  map on the underlying functions on the generators.
* `TauCeti.ContinuationCocycle.directHom_naturality`: it is natural in the module.
* `TauCeti.ContinuationCocycle.quasiIso_directHom_iff`: it is a quasi-isomorphism exactly when the
  continuation map is.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uB uM uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B}
  {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} [Fintype P] {ind : P → ℤ}

namespace TwistingCocycle

variable (f : DGAlgHom hA hB) (m : TwistingCocycle 𝒜 dA P ind)

/-- **The twisted complex with restricted coefficients.** For a morphism `f` of DG algebras and a
DG right module `M` over the target, the twisted complex of `m` with coefficients in the
restriction of scalars `f^* M` is isomorphic to the twisted complex of the pushed-forward cocycle
`f ∘ m` with coefficients in `M`, by the identity of the underlying functions on the generators. -/
noncomputable def twistedCochainComplexRestrictScalarsObjIso
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≅
      (m.map f).twistedCochainComplex M.differential M.isDGRightModule :=
  m.twistedCochainComplexMapIso (DGRightModuleCat.restrictScalarsObjIso f M) ≪≫
    m.twistedCochainComplexRestrictScalarsIso f M.isDGRightModule

/-- The isomorphism `twistedCochainComplexRestrictScalarsObjIso` is the identity of the underlying
functions on the generators. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f
    (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : (m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
      ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule).X n) :
    (twistedCochainComplexXEquiv (m.map f).mem_graded (m.map f).twisting M.isDGRightModule n
        (((m.twistedCochainComplexRestrictScalarsObjIso f M).hom.f n).hom a) : P → M) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv f M
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n a).val x) := by
  rw [twistedCochainComplexRestrictScalarsObjIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply, twistedCochainComplexRestrictScalarsIso_hom_f_apply,
    twistedCochainComplexXEquiv_restrictScalarsXEquiv, twistedCochainComplexMapIso_hom]
  funext x
  rw [restrictScalarsPiEquiv_apply]
  -- The coefficient map is stated with the module structure of an arbitrary target, which instance
  -- search matches with that of the bundled restriction only in this term form.
  have h := congrFun (m.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
    (DGRightModuleCat.restrictScalarsObjIso f M).hom n a) x
  rw [Function.comp_apply, DGRightModuleCat.restrictScalarsObjIso_hom_apply] at h
  exact congrArg DGRightModule.RestrictScalars.val h

/-- The inverse of `twistedCochainComplexRestrictScalarsObjIso` is the identity of the underlying
functions on the generators. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f
    (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : ((m.map f).twistedCochainComplex M.differential M.isDGRightModule).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n
        (((m.twistedCochainComplexRestrictScalarsObjIso f M).inv.f n).hom a) :
          P → (DGRightModuleCat.restrictScalars f).obj M) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv f M).symm
        ((twistedCochainComplexXEquiv (m.map f).mem_graded (m.map f).twisting M.isDGRightModule n
          a).val x) := by
  have h := m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f f M n
    (((m.twistedCochainComplexRestrictScalarsObjIso f M).inv.f n).hom a)
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply] at h
  funext x
  rw [h]
  exact ((DGRightModuleCat.restrictScalarsEquiv f M).symm_apply_apply _).symm

/-- **The twisted complex with restricted coefficients is natural in the module**: for a morphism
`ψ : M ⟶ N` of DG right modules over the target, the isomorphisms
`twistedCochainComplexRestrictScalarsObjIso` commute with the morphisms of twisted complexes
induced by `f^* ψ` and by `ψ`. -/
@[reassoc]
theorem twistedCochainComplexRestrictScalarsObjIso_hom_naturality
    {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) ≫
      (m.twistedCochainComplexRestrictScalarsObjIso f N).hom =
    (m.twistedCochainComplexRestrictScalarsObjIso f M).hom ≫
      (m.map f).twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    have h₁ := m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f f N n
      (((m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ)).f n).hom a)
    have h₂ := m.twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _
      ((DGRightModuleCat.restrictScalars f).map ψ) n a
    have h₃ := (m.map f).twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply _ _ ψ n
      (((m.twistedCochainComplexRestrictScalarsObjIso f M).hom.f n).hom a)
    have h₄ := m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f f M n
      a
    -- The two sides apply the two factors of each composite in turn (`HomologicalComplex.comp_f`,
    -- `ModuleCat.comp_apply`), which is the form `h₁`, `h₃` and `h₄` are stated in.
    refine h₁.trans (Eq.trans ?_ ((congrArg (ψ ∘ ·) h₄).symm.trans h₃.symm))
    funext x
    exact (congrArg _ (congrFun h₂ x)).trans (DGRightModuleCat.restrictScalars_map_apply _ ψ _)

/-- **The inverse of the twisted complex with restricted coefficients is natural in the module**:
the form of `twistedCochainComplexRestrictScalarsObjIso_hom_naturality` for the inverses. -/
@[reassoc]
theorem twistedCochainComplexRestrictScalarsObjIso_inv_naturality
    {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    (m.map f).twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ ≫
      (m.twistedCochainComplexRestrictScalarsObjIso f N).inv =
    (m.twistedCochainComplexRestrictScalarsObjIso f M).inv ≫
      m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) := by
  rw [Iso.comp_inv_eq, Category.assoc, twistedCochainComplexRestrictScalarsObjIso_hom_naturality,
    Iso.inv_hom_id_assoc]

variable {m} {m₁ : TwistingCocycle ℬ dB P ind}

/-- **The twisted complex with restricted coefficients, through a given image cocycle.** If `m₁` is
the image of `m` under `f`, the twisted complex of `m` with coefficients in the restriction of
scalars `f^* M` is isomorphic to the twisted complex of `m₁` with coefficients in `M`, by the
identity of the underlying functions on the generators. For `m₁` the cocycle `m.map f` itself this
is `twistedCochainComplexRestrictScalarsObjIso`. -/
noncomputable def twistedCochainComplexIsoOfMapEq (e : m.map f = m₁)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≅
      m₁.twistedCochainComplex M.differential M.isDGRightModule :=
  m.twistedCochainComplexRestrictScalarsObjIso f M ≪≫
    eqToIso (congrArg (twistedCochainComplex · M.differential M.isDGRightModule) e)

/-- The isomorphism `twistedCochainComplexIsoOfMapEq` is the isomorphism with restricted
coefficients followed by the identification of two equal cocycles. -/
theorem twistedCochainComplexIsoOfMapEq_def (e : m.map f = m₁)
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    twistedCochainComplexIsoOfMapEq f e M =
      m.twistedCochainComplexRestrictScalarsObjIso f M ≪≫
        eqToIso (congrArg (twistedCochainComplex · M.differential M.isDGRightModule) e) :=
  (rfl)

/-- For the image cocycle `m.map f` itself, `twistedCochainComplexIsoOfMapEq` is
`twistedCochainComplexRestrictScalarsObjIso`. -/
@[simp]
theorem twistedCochainComplexIsoOfMapEq_rfl (M : DGRightModuleCat.{uR, uB, uM} hB) :
    twistedCochainComplexIsoOfMapEq f (rfl : m.map f = m.map f) M =
      m.twistedCochainComplexRestrictScalarsObjIso f M := by
  rw [twistedCochainComplexIsoOfMapEq_def, eqToIso_refl, Iso.trans_refl]

/-- The isomorphism `twistedCochainComplexIsoOfMapEq` is the identity of the underlying functions on
the generators. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f (e : m.map f = m₁)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : (m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
      ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule).X n) :
    (twistedCochainComplexXEquiv m₁.mem_graded m₁.twisting M.isDGRightModule n
        (((twistedCochainComplexIsoOfMapEq f e M).hom.f n).hom a) : P → M) =
      fun x ↦ DGRightModuleCat.restrictScalarsEquiv f M
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n a).val x) := by
  subst e
  rw [twistedCochainComplexIsoOfMapEq_rfl]
  exact m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f f M n a

/-- The inverse of `twistedCochainComplexIsoOfMapEq` is the identity of the underlying functions on
the generators. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_inv_f (e : m.map f = m₁)
    (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : (m₁.twistedCochainComplex M.differential M.isDGRightModule).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n
        (((twistedCochainComplexIsoOfMapEq f e M).inv.f n).hom a) :
          P → (DGRightModuleCat.restrictScalars f).obj M) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv f M).symm
        ((twistedCochainComplexXEquiv m₁.mem_graded m₁.twisting M.isDGRightModule n a).val x) := by
  subst e
  rw [twistedCochainComplexIsoOfMapEq_rfl]
  exact m.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f f M n a

/-- **The isomorphism `twistedCochainComplexIsoOfMapEq` is natural in the module.** -/
@[reassoc]
theorem twistedCochainComplexIsoOfMapEq_hom_naturality (e : m.map f = m₁)
    {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) ≫
        (twistedCochainComplexIsoOfMapEq f e N).hom =
      (twistedCochainComplexIsoOfMapEq f e M).hom ≫
        m₁.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ := by
  subst e
  rw [twistedCochainComplexIsoOfMapEq_rfl, twistedCochainComplexIsoOfMapEq_rfl]
  exact m.twistedCochainComplexRestrictScalarsObjIso_hom_naturality f ψ

end TwistingCocycle

namespace ContinuationCocycle

variable {Q : Type uP} [Fintype Q] {indQ : Q → ℤ} {mP : TwistingCocycle 𝒜 dA P ind}
  {mQ : TwistingCocycle 𝒜 dA Q indQ} (f : DGAlgHom hA hB)

/-- **Continuation maps commute with restricted coefficients**: through the identifications
`TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso` of the twisted complexes with
coefficients `f^* M` with those of the pushed-forward cocycles with coefficients `M`, the
continuation map of a continuation cocycle `ν` is the continuation map of its image `f ∘ ν`. -/
@[reassoc]
theorem continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom
    (ν : ContinuationCocycle mP mQ) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.continuationHom ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (mQ.twistedCochainComplexRestrictScalarsObjIso f M).hom =
      (mP.twistedCochainComplexRestrictScalarsObjIso f M).hom ≫
        (ν.map f).continuationHom M.isDGRightModule :=
  TwistingCocycle.twistedCochainComplex_hom_ext _ _ fun n a ↦ by
    funext y
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_hom_f,
      continuationHom_f_apply, continuationMap_apply, map_sum,
      DGRightModuleCat.restrictScalarsEquiv_smul, MulOpposite.unop_op, map_ν]

/-- The form of `continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom` for the
inverse identifications. -/
@[reassoc]
theorem continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (ν : ContinuationCocycle mP mQ) (M : DGRightModuleCat.{uR, uB, uM} hB) :
    (ν.map f).continuationHom M.isDGRightModule ≫
        (mQ.twistedCochainComplexRestrictScalarsObjIso f M).inv =
      (mP.twistedCochainComplexRestrictScalarsObjIso f M).inv ≫
        ν.continuationHom ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule := by
  rw [Iso.comp_inv_eq, Category.assoc,
    continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom, Iso.inv_hom_id_assoc]

/-- **Continuation maps commute with restricted coefficients, through given image cocycles.** Let
`mP'` and `mQ'` be the images of `mP` and `mQ` under `f`, and let `ν'` be a continuation cocycle
between them whose entries are the images of those of `ν`. Through the identifications
`TwistingCocycle.twistedCochainComplexIsoOfMapEq`, the continuation map of `ν` with coefficients
`f^* M` is the continuation map of `ν'` with coefficients `M`. -/
@[reassoc]
theorem continuationHom_comp_twistedCochainComplexIsoOfMapEq_hom
    {mP' : TwistingCocycle ℬ dB P ind} {mQ' : TwistingCocycle ℬ dB Q indQ}
    (ν : ContinuationCocycle mP mQ) (ν' : ContinuationCocycle mP' mQ') (eP : mP.map f = mP')
    (eQ : mQ.map f = mQ') (hν : ∀ x y, ν'.ν x y = f (ν.ν x y))
    (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.continuationHom ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ≫
        (TwistingCocycle.twistedCochainComplexIsoOfMapEq f eQ M).hom =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f eP M).hom ≫
        ν'.continuationHom M.isDGRightModule := by
  subst eP eQ
  obtain rfl : ν' = ν.map f := ext fun x y ↦ (hν x y).trans (map_ν f ν x y).symm
  rw [TwistingCocycle.twistedCochainComplexIsoOfMapEq_rfl,
    TwistingCocycle.twistedCochainComplexIsoOfMapEq_rfl]
  exact continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_hom f ν M

/-- **Continuation maps into a pushed-forward cocycle, followed by restricted coefficients, are
natural in the module.** For a continuation cocycle `μ` from a twisting cocycle `m` over `B` to the
pushed-forward cocycle `f ∘ mQ`, the continuation map of `μ` followed by the identification
`TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso` of the twisted complex of `f ∘ mQ`
with that of `mQ` with coefficients restricted along `f` commutes with the morphisms induced by a
morphism `ψ` of DG right modules over `B` and by its restriction `f^* ψ`. -/
@[reassoc]
theorem continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_naturality
    {Q' : Type uP} [Fintype Q'] {indQ' : Q' → ℤ} {m : TwistingCocycle ℬ dB Q' indQ'}
    (μ : ContinuationCocycle m (mQ.map f)) {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ ≫
        μ.continuationHom N.isDGRightModule ≫
          (mQ.twistedCochainComplexRestrictScalarsObjIso f N).inv =
      μ.continuationHom M.isDGRightModule ≫
        (mQ.twistedCochainComplexRestrictScalarsObjIso f M).inv ≫
          mQ.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) := by
  rw [← TwistingCocycle.twistedCochainComplexRestrictScalarsObjIso_inv_naturality,
    continuationHom_twistedCochainComplexMap_assoc]

/-! ### Continuation maps into restricted coefficients -/

section RestrictedTarget

variable [DecidableEq P] (m : TwistingCocycle 𝒜 dA P ind) {m' : TwistingCocycle ℬ dB P ind}
  {nQ : TwistingCocycle ℬ dB Q indQ} (M : DGRightModuleCat.{uR, uB, uM} hB)

/-- **A continuation map followed by the identification of restricted coefficients, on the
underlying functions.** For a continuation cocycle `ν` into a cocycle `m'` equal to `f ∘ m`, its
continuation map with coefficients `M`, read in the twisted complex of `m` with coefficients
`f^* M`, sends `u` to the function whose value at `x` is `Σ_z u z · ν z x`. -/
theorem continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv_f_apply
    (ν : ContinuationCocycle nQ m') (hm : m' = m.map f) (n : ℤ)
    (u : (nQ.twistedCochainComplex M.differential M.isDGRightModule).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n
        (((ν.continuationHom M.isDGRightModule ≫
          (ofEq hB.map_one_eq_zero hm).continuationHom M.isDGRightModule ≫
            (m.twistedCochainComplexRestrictScalarsObjIso f M).inv).f n).hom u) :
          P → (DGRightModuleCat.restrictScalars f).obj M) =
      fun x ↦ (DGRightModuleCat.restrictScalarsEquiv f M).symm
        (∑ z, MulOpposite.op (ν.ν z x) •
          (twistedCochainComplexXEquiv nQ.mem_graded nQ.twisting M.isDGRightModule n u :
            Q → M) z) := by
  subst hm
  rw [ofEq_rfl, continuationHom_refl, Category.id_comp, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.comp_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexRestrictScalarsObjIso_inv_f]
  simp only [continuationHom_f_apply, continuationMap_apply]

/-- If the continuation map of `ν` with coefficients `M` is a quasi-isomorphism, so is its composite
with the identification of the restricted coefficients, for a continuation cocycle `ν` into a
cocycle `m'` equal to `f ∘ m`. -/
theorem quasiIso_continuationHom_comp_twistedCochainComplexRestrictScalarsObjIso_inv
    (ν : ContinuationCocycle nQ m') (hm : m' = m.map f)
    (hν : QuasiIso (ν.continuationHom M.isDGRightModule)) :
    QuasiIso (ν.continuationHom M.isDGRightModule ≫
      (ofEq hB.map_one_eq_zero hm).continuationHom M.isDGRightModule ≫
        (m.twistedCochainComplexRestrictScalarsObjIso f M).inv) := by
  infer_instance

end RestrictedTarget

end ContinuationCocycle

/-! ### The direct map of a continuation cocycle -/

namespace ContinuationCocycle

variable {Q : Type uP} [Fintype Q] {indQ : Q → ℤ} {m : TwistingCocycle 𝒜 dA P ind}
  {m₁ : TwistingCocycle ℬ dB P ind} {mQ : TwistingCocycle ℬ dB Q indQ} (f : DGAlgHom hA hB)
  (e : m.map f = m₁) (ν : ContinuationCocycle m₁ mQ)

/-- **The direct map of a continuation cocycle.** For a twisting cocycle `m` over `A` with image
`m₁` under `f : A → B`, a continuation cocycle `ν` over `B` from `m₁` to `mQ` and a DG right module
`M` over `B`, the morphism `f^* M ⊗ ⟨P⟩ ⟶ M ⊗ ⟨Q⟩` from the twisted complex of `m` with coefficients
in the restriction of scalars of `M` to the twisted complex of `mQ` with coefficients in `M`: read
the coefficients in `M` through `m₁`, then apply the continuation map of `ν`. -/
noncomputable def directHom (M : DGRightModuleCat.{uR, uB, uM} hB) :
    m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
        ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule ⟶
      mQ.twistedCochainComplex M.differential M.isDGRightModule :=
  (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫ ν.continuationHom M.isDGRightModule

/-- The direct map is the isomorphism `twistedCochainComplexIsoOfMapEq` followed by the continuation
map. -/
theorem directHom_def (M : DGRightModuleCat.{uR, uB, uM} hB) :
    ν.directHom f e M =
      (TwistingCocycle.twistedCochainComplexIsoOfMapEq f e M).hom ≫
        ν.continuationHom M.isDGRightModule :=
  (rfl)

/-- On the underlying functions on the generators, the direct map applies the continuation map of
`ν` to the coefficients read in `M`: its value at `y` is `∑ x, a x · ν(x, y)`. -/
@[simp]
theorem twistedCochainComplexXEquiv_directHom_f (M : DGRightModuleCat.{uR, uB, uM} hB) (n : ℤ)
    (a : (m.twistedCochainComplex ((DGRightModuleCat.restrictScalars f).obj M).differential
      ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule).X n) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting M.isDGRightModule n
        (((ν.directHom f e M).f n).hom a) : Q → M) =
      continuationMap R M ν.ν fun x ↦ DGRightModuleCat.restrictScalarsEquiv f M
        ((twistedCochainComplexXEquiv m.mem_graded m.twisting
          ((DGRightModuleCat.restrictScalars f).obj M).isDGRightModule n a).val x) := by
  rw [directHom_def, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    continuationHom_f_apply,
    TwistingCocycle.twistedCochainComplexXEquiv_twistedCochainComplexIsoOfMapEq_hom_f]

/-- **The direct map is natural in the module**: for a morphism `ψ : M ⟶ N` of DG right modules over
`B`, it commutes with the morphisms of twisted complexes induced by `f^* ψ` and by `ψ`. -/
@[reassoc]
theorem directHom_naturality {M N : DGRightModuleCat.{uR, uB, uM} hB} (ψ : M ⟶ N) :
    m.twistedCochainComplexMap _ _ ((DGRightModuleCat.restrictScalars f).map ψ) ≫
        ν.directHom f e N =
      ν.directHom f e M ≫
        mQ.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule ψ := by
  rw [directHom_def, directHom_def,
    TwistingCocycle.twistedCochainComplexIsoOfMapEq_hom_naturality_assoc, Category.assoc]
  exact whisker_eq _ (ν.continuationHom_twistedCochainComplexMap _ _ ψ).symm

/-- **The direct map is a quasi-isomorphism exactly when the continuation map is**: the two differ
by the isomorphism reading the restricted coefficients. -/
theorem quasiIso_directHom_iff (M : DGRightModuleCat.{uR, uB, uM} hB) :
    QuasiIso (ν.directHom f e M) ↔ QuasiIso (ν.continuationHom M.isDGRightModule) := by
  rw [directHom_def, quasiIso_iff_comp_left]

end ContinuationCocycle

end TauCeti
