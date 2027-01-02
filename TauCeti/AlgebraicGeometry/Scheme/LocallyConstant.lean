/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Coproduct.Basic
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic
public import TauCeti.Topology.Spectral.WLocal.Basic
import TauCeti.AlgebraicGeometry.Limits.Sigma
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Covers from locally constant labels

The fibres of a locally constant function on a scheme are open and closed subschemes, and the scheme
is their coproduct (`LocallyConstant.isIso_sigmaDesc_fiberClopens`), under which the inclusion of
the fibre over `a` is the `a`-th coprojection (`LocallyConstant.ι_inv_sigmaDesc_fiberClopens`).
The open immersion of the fibre over `a` has range `φ⁻¹(a)`
(`LocallyConstant.range_ι_fiberClopens`). Hence a locally constant function `φ : X → α` and a
morphism `g : X ⟶ Y` give a morphism from `X` to a coproduct of copies of `Y` indexed by `α`
(`LocallyConstant.toSigma`), which is an open immersion or quasi-compact if `g` is. Morphisms out of
`X` are determined by their restrictions to the fibres of `φ`
(`LocallyConstant.hom_ext_fiberClopens`), and every morphism `m` into a coproduct of copies of `Y`
is of this form: it is `toSigma` of its summand index and of its composite with the codiagonal
(`LocallyConstant.toSigma_comap_sigmaIndex`).

The fibres of a locally constant function on an affine scheme are affine clopen subschemes.
Any small injective family of labels containing its image gives a coproduct of fibre spectra
isomorphic to the original affine scheme. Labels with empty fibres give empty summands.
This construction applies
before choosing modules or quotients on the components.

When the target has split open covers, these fibre decompositions glue local sections of a
scheme morphism into a global section
(`AlgebraicGeometry.Scheme.Hom.exists_section_of_openCoversSplit`).

## References

* The Stacks Project, Tag 00EE, for clopen decompositions and idempotents.
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry PrimeSpectrum

namespace LocallyConstant

section Fiber

variable {X : Scheme.{u}} {α : Type v} (φ : LocallyConstant X α) (a : α)

/-- The inclusion of the open subscheme on the fibre `φ⁻¹(a)` has range `φ⁻¹(a)`. -/
theorem range_ι_fiberClopens :
    Set.range (Scheme.Opens.ι (φ.fiberClopens a).toOpens) = φ ⁻¹' {a} := by
  rw [Scheme.Opens.range_ι, TopologicalSpace.Clopens.coe_toOpens, coe_fiberClopens]

/-- A point lies in the range of the inclusion of the open subscheme on the fibre `φ⁻¹(a)` if and
only if `φ` takes the value `a` at it. -/
theorem mem_opensRange_ι_fiberClopens {x : X} :
    x ∈ (Scheme.Opens.ι (φ.fiberClopens a).toOpens).opensRange ↔ φ x = a := by
  rw [Scheme.Opens.opensRange_ι]
  -- membership in the open set of a clopen set is membership in the clopen set
  exact mem_fiberClopens

/-- The `Set.range` form of `LocallyConstant.mem_opensRange_ι_fiberClopens`: a point is in the
image of the open subscheme on the fibre `φ⁻¹(a)` if and only if `φ` takes the value `a` at it. -/
theorem mem_range_ι_fiberClopens {x : X} :
    x ∈ Set.range (Scheme.Opens.ι (φ.fiberClopens a).toOpens) ↔ φ x = a := by
  rw [range_ι_fiberClopens, Set.mem_preimage, Set.mem_singleton_iff]

/-- `φ` takes the value `a` at every point of the open subscheme on the fibre `φ⁻¹(a)`. It is a
pre-simp lemma, so that it fires before `Scheme.Opens.ι_apply` rewrites the inclusion. -/
@[simp↓]
theorem apply_ι_fiberClopens (x : (φ.fiberClopens a).toOpens) :
    φ (Scheme.Opens.ι (φ.fiberClopens a).toOpens x) = a :=
  (φ.mem_range_ι_fiberClopens a).mp ⟨x, rfl⟩

/-- Two morphisms out of `X` are equal if they agree on every fibre of a locally constant
function on `X`. -/
theorem hom_ext_fiberClopens {Z : Scheme.{u}} {f₁ f₂ : X ⟶ Z}
    (h : ∀ b, Scheme.Opens.ι (φ.fiberClopens b).toOpens ≫ f₁ =
      Scheme.Opens.ι (φ.fiberClopens b).toOpens ≫ f₂) : f₁ = f₂ :=
  Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover (fun b ↦ (φ.fiberClopens b).toOpens)
    (eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨φ x, mem_fiberClopens.2 rfl⟩)) _ _ h

end Fiber

section Scheme

variable {X : Scheme.{u}} {α : Type v} [Small.{u} α] (φ : LocallyConstant X α)

/-- A scheme is the coproduct of the fibres of a locally constant function on it, which are open
and closed subschemes. -/
instance isIso_sigmaDesc_fiberClopens :
    IsIso (Sigma.desc fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens) := by
  rw [← cofan_mk_inj X fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens,
    ← Cofan.nonempty_isColimit_iff_isIso_sigmaDesc]
  refine nonempty_isColimit_cofanMk_of _ ?_ fun a b hab ↦ ?_
  · simp only [Scheme.Opens.opensRange_ι]
    exact φ.iSup_toOpens_fiberClopens
  · simp only [Function.onFun, Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.coe_disjoint.mp
      (TopologicalSpace.Clopens.coe_disjoint.mpr (φ.pairwise_disjoint_fiberClopens hab))

/-- Under the decomposition of a scheme as the coproduct of the fibres of `φ`, the inclusion of
the fibre over `a` is the `a`-th coprojection. -/
@[reassoc (attr := simp)]
theorem ι_inv_sigmaDesc_fiberClopens (a : α) :
    Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫
        inv (Sigma.desc fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens) =
      Sigma.ι (fun a ↦ Scheme.Opens.toScheme (φ.fiberClopens a).toOpens) a := by
  rw [IsIso.comp_inv_eq, Sigma.ι_comp_desc]

variable {Y : Scheme.{u}} (g : X ⟶ Y)

/-- The morphism from `X` to the coproduct of copies of `Y` indexed by `α` which sends the fibre
`φ⁻¹(a)` into the `a`-th copy of `Y` by `g`. -/
noncomputable def toSigma : X ⟶ ∐ fun _ : α ↦ Y :=
  inv (Sigma.desc fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens) ≫
    Limits.Sigma.map fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫ g

/-- On the fibre `φ⁻¹(a)`, the morphism `φ.toSigma g` is `g` followed by the `a`-th coprojection. -/
@[reassoc (attr := simp)]
theorem ι_toSigma (a : α) :
    Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫ φ.toSigma g =
      Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫ g ≫ Sigma.ι (fun _ : α ↦ Y) a := by
  rw [toSigma, ι_inv_sigmaDesc_fiberClopens_assoc, Sigma.ι_map, Category.assoc]

/-- Folding the copies of `Y` together turns `φ.toSigma g` into `g`. -/
@[reassoc (attr := simp)]
theorem toSigma_sigmaDesc : φ.toSigma g ≫ Sigma.desc (fun _ ↦ 𝟙 Y) = g := by
  rw [toSigma, Category.assoc, IsIso.inv_comp_eq]
  ext a : 1
  simp

/-- The morphism `φ.toSigma g` sends a point `x` into the copy of `Y` indexed by `φ x`. -/
@[simp]
theorem sigmaIndex_toSigma (x : X) :
    TauCeti.AlgebraicGeometry.sigmaIndex (fun _ : α ↦ Y) (φ.toSigma g x) = φ x := by
  generalize ha : φ x = a
  obtain ⟨y, rfl⟩ := (φ.mem_range_ι_fiberClopens a).mpr ha
  rw [← Scheme.Hom.comp_apply, ι_toSigma, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact TauCeti.AlgebraicGeometry.sigmaIndex_ι _ _ _

/-- On a morphism `j` into `X` along which `φ` takes the constant value `a`, the morphism
`φ.toSigma g` is `g` followed by the `a`-th coprojection. -/
@[reassoc]
theorem comp_toSigma_of_forall_eq {V : Scheme.{u}} (j : V ⟶ X) {a : α} (h : ∀ v, φ (j v) = a) :
    j ≫ φ.toSigma g = j ≫ g ≫ Sigma.ι (fun _ : α ↦ Y) a := by
  obtain ⟨l, rfl⟩ : ∃ l, l ≫ Scheme.Opens.ι (φ.fiberClopens a).toOpens = j :=
    ⟨_, IsOpenImmersion.lift_fac _ _ fun _ ⟨v, hv⟩ ↦
      (φ.mem_range_ι_fiberClopens a).mpr (hv ▸ h v)⟩
  simp only [Category.assoc, ι_toSigma]

/-- **Morphisms into a coproduct of copies of `Y`.** A morphism `m` from `X` to a coproduct of
copies of `Y` is `toSigma` of the locally constant function giving the summand of each point and of
the composite of `m` with the codiagonal. With `LocallyConstant.sigmaIndex_toSigma` and
`LocallyConstant.toSigma_sigmaDesc`, this identifies such morphisms with pairs of a locally constant
function on `X` and a morphism `X ⟶ Y`. -/
theorem toSigma_comap_sigmaIndex (m : X ⟶ ∐ fun _ : α ↦ Y) :
    ((TauCeti.AlgebraicGeometry.sigmaIndex fun _ : α ↦ Y).comap m.base.hom).toSigma
      (m ≫ Sigma.desc fun _ ↦ 𝟙 Y) = m := by
  set ψ := (TauCeti.AlgebraicGeometry.sigmaIndex fun _ : α ↦ Y).comap m.base.hom
  refine ψ.hom_ext_fiberClopens fun a ↦ ?_
  -- On the fibre of `ψ` over `a`, the morphism `m` lands in the `a`-th summand.
  obtain ⟨l, hl⟩ : ∃ l, l ≫ Sigma.ι (fun _ : α ↦ Y) a =
      Scheme.Opens.ι (ψ.fiberClopens a).toOpens ≫ m := by
    refine ⟨_, IsOpenImmersion.lift_fac _ _ ?_⟩
    rintro _ ⟨x, rfl⟩
    rw [← TauCeti.AlgebraicGeometry.sigmaIndex_fiber]
    exact ψ.apply_ι_fiberClopens a x
  rw [ι_toSigma, Category.assoc, ← reassoc_of% hl, ← hl]
  simp

/-- If `g` is an open immersion, so is `φ.toSigma g`: on each fibre of `φ` it is `g` followed by a
coprojection. -/
instance isOpenImmersion_toSigma [IsOpenImmersion g] : IsOpenImmersion (φ.toSigma g) := by
  have : IsOpenImmersion
      (Limits.Sigma.map fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫ g) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff _ @IsOpenImmersion).2 fun _ ↦ inferInstance
  rw [toSigma]
  infer_instance

/-- If `g` is quasi-compact, so is `φ.toSigma g`: on each fibre of `φ`, which is closed, it is `g`
followed by a coprojection. -/
instance quasiCompact_toSigma [QuasiCompact g] : QuasiCompact (φ.toSigma g) := by
  have (a : α) : IsClosedImmersion (Scheme.Opens.ι (φ.fiberClopens a).toOpens) :=
    (Scheme.Opens.isClosedImmersion_ι_iff _).mpr (φ.fiberClopens a).isClosed
  have : QuasiCompact
      (Limits.Sigma.map fun a ↦ Scheme.Opens.ι (φ.fiberClopens a).toOpens ≫ g) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff _ @QuasiCompact).2 fun _ ↦ inferInstance
  rw [toSigma]
  infer_instance

end Scheme

variable {A : Type u} [CommRing A] {α : Type v}
  (f : LocallyConstant (PrimeSpectrum A) α)

/-- The canonical inclusion of a labelled fibre spectrum is an open immersion. -/
noncomputable instance isOpenImmersion_specMap_fiberRing (a : α) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing a)))) :=
  IsOpenImmersion.of_isLocalization (fiberIdempotent f.isLocallyConstant a)

/-- The range of a labelled fibre spectrum inclusion is exactly that labelled fibre. -/
theorem range_specMap_fiberRing (a : α) :
    Set.range (Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing a)))) = f ⁻¹' {a} := by
  calc
    _ = Set.range (PrimeSpectrum.comap (algebraMap A (f.fiberRing a))) :=
      congrArg Set.range
        (funext (Spec.map_apply (CommRingCat.ofHom (algebraMap A (f.fiberRing a)))))
    _ = _ := f.range_comap_fiberRing a

/-- The open range of the labelled fibre inclusion is its fibre-idempotent basic open. -/
@[simp]
theorem opensRange_specMap_fiberRing (a : α) :
    -- Give the immersion instance explicitly for the quotient-map simp normal form.
    @Scheme.Hom.opensRange _ _
      (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {1 - fiberIdempotent f.isLocallyConstant a}))))
      (f.isOpenImmersion_specMap_fiberRing a) =
        basicOpen (fiberIdempotent f.isLocallyConstant a) := by
  apply TopologicalSpace.Opens.ext
  rw [Scheme.Hom.coe_opensRange, f.range_specMap_fiberRing]
  exact (coe_basicOpen_fiberIdempotent f.isLocallyConstant a).symm

variable {ι : Type w} [Small.{u} ι] (e : ι ↪ α)

/-- The canonical morphism from the coproduct of fibre spectra to the original spectrum. -/
noncomputable def specCover :
    (∐ fun i : ι ↦ Spec (.of (f.fiberRing (e i)))) ⟶ Spec (.of A) :=
  Sigma.desc fun i : ι ↦ Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing (e i))))

/-- Restricting the fibre cover to a summand gives its coefficient map. -/
@[reassoc (attr := simp)]
theorem ι_specCover (i : ι) :
    Sigma.ι _ i ≫ f.specCover e =
      Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing (e i)))) :=
  Sigma.ι_comp_desc _ _

/-- A small injective family containing every label gives an isomorphism from the coproduct
of fibre spectra onto the original spectrum. -/
theorem isIso_specCover (hs : Set.range f ⊆ Set.range e) : IsIso (f.specCover e) := by
  apply (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Cofan.mk (Spec (.of A)) (fun i : ι ↦
      Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing (e i))))))).mp
  apply nonempty_isColimit_cofanMk_of
    (fun i : ι ↦ Spec.map (CommRingCat.ofHom (algebraMap A (f.fiberRing (e i)))))
  · rw [eq_top_iff]
    intro p _
    obtain ⟨i, hi⟩ := hs ⟨p, rfl⟩
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨i, ?_⟩
    rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange, f.range_specMap_fiberRing]
    exact hi.symm
  · intro i j hij
    apply TopologicalSpace.Opens.coe_disjoint.mp
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.coe_opensRange,
      f.range_specMap_fiberRing, f.range_specMap_fiberRing]
    apply Set.disjoint_left.mpr
    intro p hi hj
    exact hij (e.injective (hi.symm.trans hj))

end LocallyConstant

/-- A morphism with a section on an open neighbourhood of every point of the target admits a
global section whenever the target has split open covers. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_section_of_openCoversSplit
    {X Z : Scheme.{u}} (f : Z ⟶ X)
    (hX : TauCeti.OpenCoversSplit X)
    (hlocal : ∀ x : X, ∃ (U : X.Opens) (s : U.toScheme ⟶ Z), x ∈ U ∧ s ≫ f = U.ι) :
    ∃ s : X ⟶ Z, s ≫ f = 𝟙 X := by
  choose U s hx hs using hlocal
  have hcov : ⋃ i, (U i : Set X) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨g, hg, hgc⟩ := hX.exists_isLocallyConstant_index (fun i ↦ (U i).isOpen) hcov
  let φ : LocallyConstant X X := ⟨g, hgc⟩
  have hle (i : X) : (φ.fiberClopens i).toOpens ≤ U i := fun x hx ↦ by
    have hgi : g x = i := LocallyConstant.mem_fiberClopens.mp
      (TopologicalSpace.Clopens.mem_toOpens_iff.mp hx)
    exact hgi ▸ hg x
  let piece (i : X) := X.homOfLE (hle i) ≫ s i
  refine ⟨inv (Sigma.desc fun i : X ↦ Scheme.Opens.ι (φ.fiberClopens i).toOpens) ≫
    Sigma.desc piece, ?_⟩
  rw [Category.assoc, IsIso.inv_comp_eq]
  apply Sigma.hom_ext
  intro i
  simp only [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id, piece,
    Category.assoc, hs, Scheme.homOfLE_ι]

/-- **Simply transitive actions by a constant group, on points.** Let `ρ a : P ⟶ P` be a family of
endomorphisms over `p : P ⟶ S` indexed by `α`. The square with upper map `Sigma.desc ρ` from the
coproduct of copies of `P`, left map the codiagonal and lower and right maps `p` is cartesian, that
is `∐_α P ≅ P ×_S P` through `(a, t) ↦ (ρ a t, t)`, if and only if any two points `x`, `y` of `P`
with the same image in `S` differ by a unique locally constant function `f` with values in `α`:
on the fibre of `f` over `a`, the point `x` is `y` followed by `ρ a`. -/
theorem AlgebraicGeometry.Scheme.isPullback_sigmaDesc_iff {α : Type v} [Small.{u} α]
    {P S : Scheme.{u}} (p : P ⟶ S) (ρ : α → (P ⟶ P)) (hρ : ∀ a, ρ a ≫ p = p) :
    IsPullback (Sigma.desc ρ) (Sigma.desc fun _ : α ↦ 𝟙 P) p p ↔
      ∀ ⦃T : Scheme.{u}⦄ (x y : T ⟶ P), x ≫ p = y ≫ p →
        ∃! f : LocallyConstant T α, f.toSigma y ≫ Sigma.desc ρ = x := by
  have w : Sigma.desc ρ ≫ p = Sigma.desc (fun _ : α ↦ 𝟙 P) ≫ p :=
    Sigma.hom_ext _ _ fun a ↦ by simp [hρ]
  -- A locally constant function is recovered from its `toSigma` as the summand index.
  have hinj {T : Scheme.{u}} (y : T ⟶ P) {f g : LocallyConstant T α}
      (h : f.toSigma y = g.toSigma y) : f = g :=
    LocallyConstant.ext fun t ↦ by
      rw [← LocallyConstant.sigmaIndex_toSigma f y t, h, LocallyConstant.sigmaIndex_toSigma]
  constructor
  · intro h T x y hxy
    have e := LocallyConstant.toSigma_comap_sigmaIndex (h.lift x y hxy)
    rw [h.lift_snd] at e
    refine ⟨_, (congrArg (· ≫ Sigma.desc ρ) e).trans (h.lift_fst x y hxy), fun g hg ↦ hinj y ?_⟩
    rw [e]
    exact h.hom_ext (by rw [hg, h.lift_fst]) (by rw [h.lift_snd, LocallyConstant.toSigma_sigmaDesc])
  · intro h
    choose f hf hfu using fun (s : PullbackCone p p) ↦ h s.fst s.snd s.condition
    refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w (fun s ↦ (f s).toSigma s.snd)
      (fun s ↦ hf s) (fun s ↦ LocallyConstant.toSigma_sigmaDesc _ _) fun s m hm₁ hm₂ ↦ ?_)
    rw [← LocallyConstant.toSigma_comap_sigmaIndex m, hm₂]
    congr 1
    refine hfu s _ ?_
    dsimp only
    rw [← hm₂, LocallyConstant.toSigma_comap_sigmaIndex, hm₁]
