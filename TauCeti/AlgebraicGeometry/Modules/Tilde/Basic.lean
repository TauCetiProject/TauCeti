/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.ModuleCat.Localization
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Exactness and base change of the sheaf associated with a module

The functor `M ↦ M~` from `R`-modules to `𝒪_{Spec R}`-modules is exact. It preserves finite
colimits as a left adjoint of the global-section functor, and it preserves monomorphisms because
a section of `M~` over an open subset `U` is a family of elements of the localizations `M_p`,
`p ∈ U`, that is locally a fraction, and localization preserves injectivity.

If `M → N` is the localization of `M` away from `f`, the induced map `M~ ⟶ N~` is bijective
on sections over every open contained in the basic open `D(f)`.
Since the sections of `M~` over `D(f)` form the localization `M_f`, the restriction of `M~` to
`D(f)` is zero exactly when every element of `M` is killed by a power of `f`.

For a ring map `φ : R ⟶ S` and an `R`-module `M`, the pullback of the quasi-coherent sheaf `M~`
along `Spec φ : Spec S ⟶ Spec R` is the sheaf associated with the base change `S ⊗_R M`:
`(Spec φ)^* M~ ≅ (S ⊗_R M)~`, naturally in `M`.

Both functors `M ↦ (Spec φ)^* M~` and `M ↦ (S ⊗_R M)~` are left adjoint to taking global sections
followed by restriction of scalars along `φ`, so the isomorphism is the uniqueness of left
adjoints. On global sections it sends the pullback of the section `m` of `M~` to the section
`1 ⊗ m`.

As an application, the sheaf associated with a finitely generated projective `R`-module is
finite locally free. Every prime `p` of `R` has a basic open neighbourhood `D(r)` on which `M_r`
is a finite free `R_r`-module. Since `D(r) ≅ Spec R_r`, the restriction of `M~` to `D(r)` is the
pullback of `M~` to `Spec R_r`, which is the sheaf associated with `R_r ⊗_R M ≅ M_r`, hence
free of finite rank.

Since `M~` is left adjoint to taking global sections, with unit the map `M → Γ(M~)`, a morphism
out of `M~` is determined by where it sends the global sections coming from `M`.

The unit `M → Γ(M~, ⊤)` is bijective and `R → Γ(Spec R, ⊤)` is bijective, so `Γ(M~, ⊤)` is the
base change of `M` along `R → Γ(Spec R, ⊤)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.tilde_map_app_injective`: an injective linear map `M ⟶ N` induces
  injective maps `M~(U) ⟶ N~(U)` on sections;
* `TauCeti.AlgebraicGeometry.preservesFiniteLimits_tildeFunctor`: the functor `M ↦ M~` preserves
  finite limits, hence (with its preservation of colimits) short exact sequences;
* `TauCeti.AlgebraicGeometry.subsingleton_tilde_of_forall_notMem_support`: the sections of
  `M~` over `U` vanish when `U` misses the support of `M`;
* `TauCeti.AlgebraicGeometry.isZero_tilde_restrict_basicOpen_iff`: `M~` restricts to zero on
  `D(f)` exactly when every element of `M` is killed by a power of `f`, and
  `TauCeti.AlgebraicGeometry.isZero_tilde_restrict_iSup_basicOpen_iff` is the version for a union
  of basic opens; in particular, by
  `TauCeti.AlgebraicGeometry.isZero_tilde_restrict_of_le_basicOpen_of_smul_eq_zero`, `M~`
  restricts to zero on every open inside `D(f)` when `f` annihilates `M`;
* `Scheme.Modules.tildeKernelIso`: the affine computation of ambient kernels of morphisms
  between quasicoherent sheaves, with `tildeKernelIso_hom_comp_ι` identifying the kernel inclusion;
* `TauCeti.AlgebraicGeometry.bijective_tilde_map_app_of_le_basicOpen`: localization away from
  `f` induces bijections on sections over opens contained in `D(f)`;
* `TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso`: the isomorphism
  `(Spec φ)^* M~ ≅ (S ⊗_R M)~`, natural in `M`;
* `TauCeti.AlgebraicGeometry.unit_tildeFunctorCompPullbackIso_hom_app`: its characterization
  on global sections;
* `TauCeti.AlgebraicGeometry.tildeFunctorCompRestrictFunctorAwayIso`: the isomorphism
  `M~|_{Spec R_g} ≅ M_g~` between the restriction of `M~` to the basic open `Spec R_g` and the
  sheaf associated with the localization `M_g`, natural in `M`;
* `TauCeti.AlgebraicGeometry.isFiniteLocallyFree_tilde`: `M~` is finite locally free when `M`
  is finitely generated and projective;
* `TauCeti.AlgebraicGeometry.tilde_hom_ext`: a morphism out of `M~` is determined by its values
  on the global sections coming from `M`;
* `TauCeti.AlgebraicGeometry.tilde_toOpen_self`: the section of `A~` given by `r : A` is the
  global function `r` on `Spec A`;
* `TauCeti.AlgebraicGeometry.tilde_map_smul_id`: on `M~`, multiplication by `r` on `M` induces
  multiplication by the global function `r`;
* `AlgebraicGeometry.Scheme.Modules.moduleSpecΓFunctor_map_bijective`: morphisms of
  quasi-coherent modules on `Spec R` are the `R`-linear maps of their global sections.
* `AlgebraicGeometry.isBaseChange_tildeToTop`: the `R`-linear map `M → Γ(M~, ⊤)` exhibits
  `Γ(M~, ⊤)` as the base change of `M` along `R → Γ(Spec R, ⊤)`.

## References

* R. Hartshorne, *Algebraic Geometry*, Proposition II.5.2 (a) (exactness) and (e) (base change)
* [The Stacks Project, Tag 00NX](https://stacks.math.columbia.edu/tag/00NX)
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-- The associated-sheaf functor on the spectrum of an unbundled ring is additive. -/
instance additive_tildeFunctor_commRingCatOf (R : Type u) [CommRing R] :
    (tilde.functor (.of R)).Additive :=
  -- The bundled target avoids unification through the coercion from `CommRingCat.of R`.
  have h (A : CommRingCat.{u}) : (tilde.functor A).Additive := inferInstance
  h (.of R)

/-- A mapped associated-sheaf morphism sends the section of an element to the
section of its image. -/
theorem tilde_map_val_app_toOpen {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (U : (Spec R).Opens) (m : M) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    ((tilde.map f).val.app (.op U) (tilde.toOpen M U m) = tilde.toOpen N U (f m)) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app f U) m

/-- The associated-sheaf counit recovers a global section from its associated section. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.fromTildeΓ_val_app_toOpen_top
    {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (m : (moduleSpecΓFunctor (R := R)).obj N) :
    dsimp% only [sheafCompose_obj_obj, Functor.comp_obj, CommRingCat.forgetToRingCat_obj]
    (N.fromTildeΓ.val.app (.op ⊤)
        (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj N) ⊤ m) = m) := by
  have h := ConcreteCategory.congr_hom (Scheme.Modules.toOpen_fromTildeΓ_app N ⊤) m
  -- The sheaf-level equation uses the underlying sheaf of `N`; `erw` unfolds the
  -- scheme-module section wrappers to apply composition and match the counit's source.
  erw [ConcreteCategory.comp_apply] at h
  erw [h]
  simp only [homOfLE_refl, op_id]
  exact ConcreteCategory.congr_hom ((modulesSpecToSheaf.obj N).obj.map_id (.op ⊤)) m

variable {R : CommRingCat.{u}} in
/-- The unit of the tilde adjunction is the canonical map to global sections. -/
theorem tilde_adjunction_unit :
    (tilde.adjunction (R := R)).unit = tilde.toTildeΓNatIso.hom := rfl

variable {R : CommRingCat.{u}} in
/-- The unit of the tilde adjunction at an `R`-module `M` is the map `tilde.toOpen M ⊤` from `M` to
the global sections of `M~`. -/
theorem tilde_adjunction_unit_app (M : ModuleCat.{u} R) :
    (tilde.adjunction (R := R)).unit.app M = tilde.toOpen M ⊤ := by
  rw [tilde_adjunction_unit, tilde.toTildeΓNatIso]
  exact (NatIso.ofComponents_hom_app _ _ M).trans (tilde.isoTop_hom M)

section Exactness

variable {R : CommRingCat.{u}}

/-- The map `M~(U) ⟶ N~(U)` on sections induced by an injective linear map `f : M ⟶ N` is
injective. -/
theorem tilde_map_app_injective {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (hf : Function.Injective f.hom) (U : (Spec R).Opensᵒᵖ) :
    Function.Injective ((tilde.map f).val.app U) := by
  -- A section of `M~` over `U` is a family of elements of the localizations `M_p`, `p ∈ U`, and
  -- `tilde.map f` acts on it pointwise through the localized maps `M_p ⟶ N_p`.
  have hloc (p : PrimeSpectrum R) :
      Function.Injective (StructureSheaf.Localizations.comapFun f.hom p) := by
    intro a b hab
    induction a using LocalizedModule.induction_on with | h a s => ?_
    induction b using LocalizedModule.induction_on with | h b t => ?_
    simp only [StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq,
      Submonoid.smul_def] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    refine ⟨⟨c.val, c.property⟩, hf ?_⟩
    rw [map_smul, map_smul, map_smul, map_smul]
    exact hc
  intro s t hst
  exact Subtype.ext (funext fun p ↦ hloc p.val (congr_arg (fun x ↦ x.val p) hst))

/-- The functor `M ↦ M~` sends monomorphisms of `R`-modules to monomorphisms of
`𝒪_{Spec R}`-modules. -/
instance mono_tilde_map {M N : ModuleCat.{u} R} (f : M ⟶ N) [Mono f] : Mono (tilde.map f) :=
  (SheafOfModules.forget _).mono_of_mono_map <| PresheafOfModules.mono_of_injective fun U ↦
    tilde_map_app_injective f ((ModuleCat.mono_iff_injective f).mp ‹_›) U

/-- The functor `M ↦ M~` is left exact. Being a left adjoint, it is also right exact, so it sends
short exact sequences of `R`-modules to short exact sequences of `𝒪_{Spec R}`-modules. -/
instance preservesFiniteLimits_tildeFunctor : PreservesFiniteLimits (tilde.functor R) := by
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mp inferInstance
    S hS).1, inferInstanceAs (Mono (tilde.map S.f))⟩

/-- The associated-sheaf functor on the spectrum of an unbundled ring is left exact. -/
instance preservesFiniteLimits_tildeFunctor_commRingCatOf (S : Type u) [CommRing S] :
    PreservesFiniteLimits (tilde.functor (.of S)) :=
  -- As for `additive_tildeFunctor_commRingCatOf`, the bundled target avoids unification through
  -- the coercion from `CommRingCat.of S`.
  have h (A : CommRingCat.{u}) : PreservesFiniteLimits (tilde.functor A) := inferInstance
  h (.of S)

/-- The associated-sheaf functor on the spectrum of an unbundled ring is right exact. -/
instance preservesFiniteColimits_tildeFunctor_commRingCatOf (S : Type u) [CommRing S] :
    PreservesFiniteColimits (tilde.functor (.of S)) :=
  have h (A : CommRingCat.{u}) : PreservesFiniteColimits (tilde.functor A) := inferInstance
  h (.of S)

/-- The kernel of a morphism of quasicoherent sheaves on a spectrum is the sheaf associated
with the kernel of its map on global sections. The comparison uses the counit of
`tilde.adjunction` and the canonical kernel comparison of the exact tilde functor. -/
def _root_.AlgebraicGeometry.Scheme.Modules.tildeKernelIso
    {M N : (Spec R).Modules} (f : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    tilde (kernel ((moduleSpecΓFunctor (R := R)).map f)) ≅ kernel f :=
  PreservesKernel.iso (tilde.functor R) _ ≪≫
    kernel.mapIso _ _
      (@asIso _ _ _ _ M.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) M))
      (@asIso _ _ _ _ N.fromTildeΓ
        (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) N))
      ((tilde.adjunction (R := R)).counit.naturality f)

/-- The affine kernel comparison intertwines kernel inclusions through the counit of the
tilde/global-sections adjunction. -/
@[reassoc (attr := simp)]
theorem _root_.AlgebraicGeometry.Scheme.Modules.tildeKernelIso_hom_comp_ι
    {M N : (Spec R).Modules} (f : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (Scheme.Modules.tildeKernelIso f).hom ≫ kernel.ι f =
      (tilde.functor R).map (kernel.ι ((moduleSpecΓFunctor (R := R)).map f)) ≫
        M.fromTildeΓ := by
  rw [Scheme.Modules.tildeKernelIso]
  -- The composite comparison lives in the sheaf category underlying `(Spec R).Modules`.
  -- `erw` identifies these category wrappers before applying the kernel comparison formulas.
  erw [Iso.trans_hom, Category.assoc, kernel.mapIso_hom]
  simp only [kernel.lift_ι, PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι_assoc _ _ _

/-- If no point of an open `U` lies in the support of `M`, i.e. `M_p = 0` for every `p ∈ U`, the
sections of `M~` over `U` vanish: they are families of elements of the localizations `M_p`,
`p ∈ U`. -/
theorem subsingleton_tilde_of_forall_notMem_support {M : ModuleCat.{u} R} {U : (Spec R).Opens}
    (h : ∀ p : PrimeSpectrum R, p ∈ U → p ∉ Module.support R M) :
    Subsingleton Γ(tilde M, U) :=
  ⟨fun _ _ ↦ Subtype.ext (funext fun p ↦
    (Module.notMem_support_iff.mp (h p.val p.property)).elim _ _)⟩

end Exactness

section Localization

variable {R : CommRingCat.{u}}

/-- If `g : M → N` is the localization of `M` away from `f`, then at every prime `p` not
containing `f` the localized map `M_p → N_p` is bijective. -/
theorem bijective_comapFun_of_isLocalizedModule {M N : ModuleCat.{u} R} (g : M ⟶ N) (f : R)
    [IsLocalizedModule (.powers f) g.hom] (p : PrimeSpectrum R) (hp : f ∉ p.asIdeal) :
    Function.Bijective (StructureSheaf.Localizations.comapFun g.hom p) := by
  have hpow (n : ℕ) : f ^ n ∈ p.asIdeal.primeCompl := fun h ↦ hp (p.isPrime.mem_of_pow_mem n h)
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · induction a using LocalizedModule.induction_on with | h a s => ?_
    induction b using LocalizedModule.induction_on with | h b t => ?_
    simp only [StructureSheaf.Localizations.comapFun_mk, LocalizedModule.mk_eq,
      Submonoid.smul_def] at hab ⊢
    obtain ⟨c, hc⟩ := hab
    rw [← map_smul, ← map_smul, ← map_smul, ← map_smul] at hc
    -- `g` identifies elements that agree after multiplication by a power of `f`, and `f ∉ p`
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalizedModule.exists_of_eq (S := .powers f) hc
    refine ⟨⟨f ^ n * c, p.asIdeal.primeCompl.mul_mem (hpow n) c.property⟩, ?_⟩
    simpa only [Submonoid.smul_def, mul_smul, RingHom.id_apply] using hn
  · induction b using LocalizedModule.induction_on with | h b s => ?_
    -- every element of `N` is `g a / f ^ n`
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalizedModule.surj (.powers f) g.hom b
    refine ⟨LocalizedModule.mk a ⟨f ^ n * s, p.asIdeal.primeCompl.mul_mem (hpow n) s.property⟩,
      ?_⟩
    rw [StructureSheaf.Localizations.comapFun_mk]
    simp only [Submonoid.smul_def] at ha
    rw [← ha]
    exact LocalizedModule.mk_cancel_common_left ⟨f ^ n, hpow n⟩ s b

/-- **The associated sheaf of a localization away from `f` agrees over `D(f)`**: if `g : M → N`
is the localization of `M` away from `f`, then `M~ ⟶ N~` is bijective on sections over every
open contained in the basic open `D(f)`. -/
theorem bijective_tilde_map_app_of_le_basicOpen {M N : ModuleCat.{u} R} (g : M ⟶ N) (f : R)
    [IsLocalizedModule (.powers f) g.hom] {U : (Spec R).Opens}
    (hU : U ≤ PrimeSpectrum.basicOpen f) :
    Function.Bijective ((tilde.map g).val.app (.op U)) := by
  -- A section over `U` is a family of elements of the `M_q`, `q ∈ U`, which is locally a
  -- fraction, and `tilde.map g` acts on it pointwise through the bijections `M_q → N_q`.
  have he (q : U) := bijective_comapFun_of_isLocalizedModule g f q.val (hU q.property)
  refine ⟨fun s t hst ↦ Subtype.ext (funext fun q ↦ (he q).1 (congr_arg (fun x ↦ x.val q) hst)),
    fun t ↦ ?_⟩
  let s : Π q : U, StructureSheaf.Localizations M q.val :=
    fun q ↦ Function.surjInv (he q).2 (t.val q)
  have hs (q : U) : StructureSheaf.Localizations.comapFun g.hom q.val (s q) = t.val q :=
    Function.surjInv_eq (he q).2 _
  refine ⟨⟨s, fun q ↦ ?_⟩, Subtype.ext (funext hs)⟩
  -- Near `q`, the section `t` is a fraction `n / h`; writing `f ^ k • n = g a`, the pointwise
  -- preimage `s` is the fraction `a / (f ^ k * h)` there.
  obtain ⟨V, hqV, i, n, h, w⟩ := t.property q
  obtain ⟨⟨a, _, k, rfl⟩, ha⟩ := IsLocalizedModule.surj (.powers f) g.hom n
  refine ⟨V, hqV, i, a, f ^ k * h, fun x ↦ ?_⟩
  obtain ⟨hh, hx⟩ := w x
  have hfk : f ^ k ∉ x.val.asIdeal :=
    fun hk ↦ hU (i.le x.property) (x.val.isPrime.mem_of_pow_mem k hk)
  have hfx : f ^ k * h ∉ x.val.asIdeal := x.val.asIdeal.primeCompl.mul_mem hfk hh
  refine ⟨hfx, (he _).1 ?_⟩
  dsimp only at hx ⊢
  refine ((hs (i x)).trans hx).trans
    (Eq.trans ?_ (StructureSheaf.Localizations.comapFun_mk g.hom _ a ⟨f ^ k * h, hfx⟩).symm)
  simp only [Submonoid.smul_def] at ha
  rw [← ha]
  exact (LocalizedModule.mk_cancel_common_left ⟨f ^ k, hfk⟩ ⟨h, hh⟩ n).symm

/-- `M~` restricts to zero on the union of the basic opens `D(f i)` exactly when every element of
`M` is killed by a power of each `f i`, the power depending on the element. -/
theorem isZero_tilde_restrict_iSup_basicOpen_iff {ι : Type*} (f : ι → R) (M : ModuleCat.{u} R) :
    IsZero ((tilde M).restrict (⨆ i, (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv (f i))).ι) ↔
      ∀ i, Module.IsTorsion' M (Submonoid.powers (f i)) := by
  rw [Scheme.Modules.isZero_restrict_iff]
  refine ⟨fun h i m ↦ ?_, fun h V hV ↦ subsingleton_tilde_of_forall_notMem_support fun p hp ↦ ?_⟩
  -- Mathlib's instance `IsLocalizedModule.Away (f i) (tilde.toOpen M (basicOpen (f i))).hom`
  -- identifies the sections of `M~` over `D(f i)` with the localization `M_{f i}`.
  · obtain ⟨r, hr, hm⟩ := (IsLocalizedModule.subsingleton_iff (.powers (f i))
      (tilde.toOpen M (PrimeSpectrum.basicOpen (f i))).hom).1
      (h _ ((basicOpen_eq_of_affine (f i)).symm.trans_le
        (le_iSup (fun i ↦ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv (f i))) i))) m
    exact ⟨⟨r, hr⟩, hm⟩
  · obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hV hp)
    rw [basicOpen_eq_of_affine] at hi
    have : Subsingleton (LocalizedModule.Away (f i) M) :=
      LocalizedModule.subsingleton_iff.2 fun m ↦ (@h i m).elim fun r hr ↦ ⟨r, r.property, hr⟩
    exact Set.disjoint_left.1 (LocalizedModule.subsingleton_iff_disjoint.1 this) hi

/-- `M~` restricts to zero on the basic open `D(f)` exactly when every element of `M` is killed by
a power of `f`, the power depending on the element. -/
@[simp]
theorem isZero_tilde_restrict_basicOpen_iff (f : R) (M : ModuleCat.{u} R) :
    IsZero ((tilde M).restrict ((Spec R).basicOpen ((Scheme.ΓSpecIso R).inv f)).ι) ↔
      Module.IsTorsion' M (Submonoid.powers f) := by
  have hW : ⨆ _ : Unit, (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv f) =
      (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv f) := iSup_const
  have h := isZero_tilde_restrict_iSup_basicOpen_iff (fun _ : Unit ↦ f) M
  rwa [hW, forall_const] at h

/-- If `f` annihilates the `R`-module `M`, then `M~` restricts to zero on any open `W ⊆ D(f)`. -/
theorem isZero_tilde_restrict_of_le_basicOpen_of_smul_eq_zero {M : ModuleCat.{u} R} (f : R)
    (hf : ∀ m : M, f • m = 0) {W : (Spec R).Opens} (hW : W ≤ PrimeSpectrum.basicOpen f) :
    IsZero ((tilde M).restrict W.ι) :=
  (Scheme.Modules.isZero_restrict_iff _ _).2 fun V hV ↦ (Scheme.Modules.isZero_restrict_iff _ _).1
    ((isZero_tilde_restrict_basicOpen_iff f M).2 fun m ↦ ⟨⟨f, Submonoid.mem_powers f⟩, hf m⟩) V
    (hV.trans (hW.trans_eq (basicOpen_eq_of_affine f).symm))

end Localization

section BaseChange

open scoped ChangeOfRings

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Global sections of the pushforward along `Spec φ` are the global sections upstairs, with
scalars restricted along `φ`. -/
def pushforwardCompModuleSpecΓFunctorIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (.op ⊤))

private lemma pushforwardCompModulesSpecToSheafIso_hom_app_top_apply
    (N : (Spec S).Modules)
    (x : (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj N)).obj.obj
      (.op ⊤)) :
    ((pushforwardCompModulesSpecToSheafIso φ).hom.app N).hom.app (.op ⊤) x = x := rfl

private lemma pushforwardCompModulesSpecToSheafIso_inv_app_top_apply
    (N : (Spec S).Modules)
    (x : ((modulesSpecToSheaf.obj N).obj.obj (.op ⊤))) :
    ((pushforwardCompModulesSpecToSheafIso φ).inv.app N).hom.app (.op ⊤) x = x := rfl

/-- `pushforwardCompModuleSpecΓFunctorIso` is the identity on global sections. -/
@[simp]
lemma pushforwardCompModuleSpecΓFunctorIso_hom_app_apply (N : (Spec S).Modules)
    (x : (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj N)) :
    (_root_.ModuleCat.Hom.hom ((pushforwardCompModuleSpecΓFunctorIso φ).hom.app N) :
      (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj N) →ₗ[R]
        (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj N)) x = x :=
  pushforwardCompModulesSpecToSheafIso_hom_app_top_apply φ N x

/-- The inverse of `pushforwardCompModuleSpecΓFunctorIso` is the identity on global sections. -/
@[simp]
lemma pushforwardCompModuleSpecΓFunctorIso_inv_app_apply (N : (Spec S).Modules)
    (x : (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj N)) :
    (_root_.ModuleCat.Hom.hom ((pushforwardCompModuleSpecΓFunctorIso φ).inv.app N) :
      (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj N) →ₗ[R]
        (moduleSpecΓFunctor (R := R)).obj
          ((Scheme.Modules.pushforward (Spec.map φ)).obj N)) x = x :=
  pushforwardCompModulesSpecToSheafIso_inv_app_top_apply φ N x

/-- The pullback along `Spec φ` of the sheaf associated with an `R`-module `M` is the sheaf
associated with the base change `S ⊗_R M`, naturally in `M`. -/
def tildeFunctorCompPullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (((tilde.adjunction (R := R)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (pushforwardCompModuleSpecΓFunctorIso φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))

/-- The pullback comparison is conjugate to the global-sections comparison for pushforward. -/
theorem conjugateEquiv_tildeFunctorCompPullbackIso_inv :
    conjugateEquiv
        ((tilde.adjunction (R := R)).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
        ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))
        (tildeFunctorCompPullbackIso φ).inv =
      (pushforwardCompModuleSpecΓFunctorIso φ).hom := by
  let adj₁ := (tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))
  let adj₂ := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))
  let e := pushforwardCompModuleSpecΓFunctorIso φ
  let adj' := adj₁.ofNatIsoRight e
  have h₁ : conjugateEquiv adj₁ adj' (𝟙 _) = e.hom := by
    apply NatTrans.ext
    funext A
    rw [conjugateEquiv_apply_app, NatTrans.id_app]
    -- The transported adjunction has the same left functor and its unit is
    -- the original unit followed by the comparison of right adjoints.
    change (adj₁.ofNatIsoRight e).unit.app _ ≫ _ = _
    simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
      Category.assoc]
    -- Naturality matches the right adjoints after reducing the local aliases for
    -- the two composite functors in `e`.
    erw [CategoryTheory.Functor.map_id, Category.id_comp, ← e.hom.naturality,
      Adjunction.right_triangle_components_assoc]
  have h₂ : conjugateEquiv adj' adj₂ (tildeFunctorCompPullbackIso φ).inv = 𝟙 _ := by
    unfold tildeFunctorCompPullbackIso Adjunction.leftAdjointUniq
    exact (conjugateEquiv adj' adj₂).apply_symm_apply _
  change conjugateEquiv adj₁ adj₂ _ = e.hom
  rw [← Category.comp_id (tildeFunctorCompPullbackIso φ).inv,
    ← conjugateEquiv_comp adj₁ adj' adj₂, h₁, h₂, Category.comp_id]


section AffineChart

open Scheme.Modules

variable {A : CommRingCat.{u}} {Y : Scheme.{u}} (g : Y ⟶ Spec A)
  {W : Y.Opens} (hW : IsAffineOpen W)

/-- Restricting a pulled-back tilde sheaf to an affine chart is scalar extension to the chart ring
followed by transport from its spectrum. -/
def restrictPullbackTildeIso :
    tilde.functor A ⋙ pullback g ⋙ restrictFunctor W.ι ≅
      ModuleCat.extendScalars (Spec.preimage (hW.fromSpec ≫ g)).hom ⋙
        tilde.functor (Y.presheaf.obj (Opposite.op W)) ⋙ pullback hW.isoSpec.hom :=
  let f := Spec.preimage (hW.fromSpec ≫ g)
  let sq : CommSq W.ι hW.isoSpec.hom g (Spec.map f) :=
    ⟨by rw [Spec.map_preimage, ← Category.assoc, hW.isoSpec_hom_fromSpec]⟩
  let e := Functor.isoWhiskerLeft (pullback g) (restrictFunctorIsoPullback W.ι) ≪≫
    pullbackCompIsoOfCommSq sq
  Functor.isoWhiskerLeft (tilde.functor A) e ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildeFunctorCompPullbackIso f) _ ≪≫
    Functor.associator _ _ _

/-- At a module, the chart comparison composes pullbacks around the commutative square and then
uses the tilde comparison along the induced map of affine spectra. -/
theorem restrictPullbackTildeIso_hom_app (M : ModuleCat.{u} A) :
    let f := Spec.preimage (hW.fromSpec ≫ g)
    let sq : CommSq W.ι hW.isoSpec.hom g (Spec.map f) :=
      ⟨by rw [Spec.map_preimage, ← Category.assoc, hW.isoSpec_hom_fromSpec]⟩
    (restrictPullbackTildeIso g hW).hom.app M =
      (restrictFunctorIsoPullback W.ι).hom.app
          ((Scheme.Modules.pullback g).obj ((tilde.functor A).obj M)) ≫
        (pullbackCompIsoOfCommSq sq).hom.app ((tilde.functor A).obj M) ≫
          (Scheme.Modules.pullback hW.isoSpec.hom).map
            ((tildeFunctorCompPullbackIso f).hom.app M) := by
  simp only [restrictPullbackTildeIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.comp_id, Category.id_comp, Category.assoc]

end AffineChart

/-- The characteristic property of `tildeFunctorCompPullbackIso` on global sections: it sends the
pullback of the section `m` of `M~` to the section `1 ⊗ m` of `(S ⊗_R M)~`. -/
@[simp]
theorem unit_tildeFunctorCompPullbackIso_hom_app (M : ModuleCat.{u} R) :
    (tilde.adjunction (R := R)).unit.app M ≫
      (moduleSpecΓFunctor (R := R)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)) ≫
      (pushforwardCompModuleSpecΓFunctorIso φ).hom.app _ ≫
      (ModuleCat.restrictScalars φ.hom).map
        ((moduleSpecΓFunctor (R := S)).map ((tildeFunctorCompPullbackIso φ).hom.app M)) =
    (ModuleCat.extendRestrictScalarsAdj φ.hom).unit.app M ≫
      (ModuleCat.restrictScalars φ.hom).map ((tilde.adjunction (R := S)).unit.app _) := by
  have := Adjunction.unit_leftAdjointUniq_hom_app
    (((tilde.adjunction (R := R)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
        (pushforwardCompModuleSpecΓFunctorIso φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))) M
  simp only [Adjunction.comp_unit_app, Functor.comp_map] at this
  exact this

/-- On associated global sections, the affine pullback comparison sends the image of `m`
under the pullback adjunction unit to the associated section of `1 ⊗ m`. -/
theorem tildeFunctorCompPullbackIso_hom_app_unit_toOpen (M : ModuleCat.{u} R) (m : M) :
    dsimp% only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj,
      CategoryTheory.sheafCompose_obj_obj, CommRingCat.forgetToRingCat_obj]
    (((tildeFunctorCompPullbackIso φ).hom.app M).val.app (.op ⊤)
        (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)).val.app
          (.op ⊤) (tilde.toOpen M ⊤ m)) =
      tilde.toOpen ((ModuleCat.extendScalars φ.hom).obj M) ⊤ ((1 : S) ⊗ₜ[R,φ.hom] m)) := by
  -- The global-section functors and restriction of scalars retain the underlying functions.
  exact ConcreteCategory.congr_hom (unit_tildeFunctorCompPullbackIso_hom_app φ M) m

/-- Global sections of an associated-sheaf morphism send the section of `m` to that of its
image. -/
@[simp]
theorem moduleSpecΓFunctor_map_tilde_map {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (ψ : M ⟶ N) (m : M) :
    dsimp% only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj]
    moduleSpecΓFunctor.map (tilde.map ψ) (tilde.toTildeΓNatIso.hom.app M m) =
      tilde.toTildeΓNatIso.hom.app N (ψ m) :=
  (ConcreteCategory.congr_hom (tilde.toTildeΓNatIso.hom.naturality ψ) m).symm

/-- On global sections, the affine pullback comparison takes the pulled-back associated
section of `m` to that of `1 ⊗ m`. -/
@[simp]
theorem moduleSpecΓFunctor_map_tildeFunctorCompPullbackIso_hom_app
    (M : ModuleCat.{u} R) (m : M) :
    dsimp% only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.id_obj]
    moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso φ).hom.app M)
      (moduleSpecΓFunctor.map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M))
        (tilde.toTildeΓNatIso.hom.app M m)) =
      tilde.toTildeΓNatIso.hom.app ((ModuleCat.extendScalars φ.hom).obj M)
        ((1 : S) ⊗ₜ[R, φ.hom] m) :=
  tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ M m

/-- On associated global sections, affine pullback followed by a tilde morphism sends
`m` to the associated section of the image of `1 ⊗ m`. -/
theorem moduleSpecΓFunctor_map_comp_tilde_map {R' S' : CommRingCat.{u}} (φ : R' ⟶ S')
    {M : ModuleCat.{u} R'} {N : ModuleCat.{u} S'} (ψ : (ModuleCat.extendScalars φ.hom).obj M ⟶ N)
    (m : M) :
    moduleSpecΓFunctor.map ((tildeFunctorCompPullbackIso φ).hom.app M ≫ tilde.map ψ)
        (moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M))
          (tilde.toTildeΓNatIso.hom.app M m)) =
      tilde.toTildeΓNatIso.hom.app N (ψ ((1 : S') ⊗ₜ[R', φ.hom] m)) :=
  (ConcreteCategory.congr_hom (Functor.map_comp moduleSpecΓFunctor _ _) _).trans <|
    (congrArg (moduleSpecΓFunctor.map (tilde.map ψ)).hom
      (moduleSpecΓFunctor_map_tildeFunctorCompPullbackIso_hom_app φ M m)).trans
        (moduleSpecΓFunctor_map_tilde_map ψ _)

end BaseChange

section RestrictAway

open Scheme.Modules

variable {R : CommRingCat.{u}} (g : R)

/-- The restriction of the sheaf `M~` associated with an `R`-module `M` to the basic open
`Spec R_g ⟶ Spec R` is the sheaf associated with the localization `M_g`, naturally in `M`. -/
def tildeFunctorCompRestrictFunctorAwayIso :
    tilde.functor R ⋙
        restrictFunctor (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))) ≅
      ModuleCat.localizedModuleFunctor (Submonoid.powers g) ⋙
        tilde.functor (.of (Localization.Away g)) :=
  Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback _) ≪≫ tildeFunctorCompPullbackIso _ ≪≫
    Functor.isoWhiskerRight
      (ModuleCat.localizedModuleFunctorIsoExtendScalars.{u, u} (Submonoid.powers g)).symm _

/-- The component of `tildeFunctorCompRestrictFunctorAwayIso` at `M`: the comparison of
restriction with pullback, then `tildeFunctorCompPullbackIso`, then the identification of
`R_g ⊗_R M` with `M_g`. -/
theorem tildeFunctorCompRestrictFunctorAwayIso_hom_app (M : ModuleCat.{u} R) :
    (tildeFunctorCompRestrictFunctorAwayIso g).hom.app M =
      (restrictFunctorIsoPullback _).hom.app ((tilde.functor R).obj M) ≫
        (tildeFunctorCompPullbackIso _).hom.app M ≫
        (tilde.functor _).map ((ModuleCat.localizedModuleFunctorIsoExtendScalars.{u, u}
          (Submonoid.powers g)).inv.app M) := by
  simp [tildeFunctorCompRestrictFunctorAwayIso]

end RestrictAway

section FiniteLocallyFree

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

/-- A basis of `M_r` over `R_r` trivializes `M~` over the basic open `D(r)`: the restriction of
`M~` to `D(r) ≅ Spec R_r` is the pullback of `M~` to `Spec R_r`, which is the sheaf associated
with `R_r ⊗_R M ≅ M_r`. -/
private def overBasicOpenIsoFree (r : R) {ι : Type u}
    (b : Module.Basis ι (Localization.Away r) (LocalizedModule.Away r M)) :
    -- `Spec R` is definitionally `PrimeSpectrum R`, but the `Opens` type carries the
    -- scheme category instance needed by `over`.
    (tilde M).over (show (Spec R).Opens from PrimeSpectrum.basicOpen r) ≅
      SheafOfModules.free ι :=
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let φ : R ⟶ CommRingCat.of (Localization.Away r) := CommRingCat.ofHom (algebraMap _ _)
  let e := basicOpenIsoSpecAway r
  let E := Scheme.Modules.overEquiv U
  let N := tilde M
  -- Pullbacks and the inverse of `E` are left adjoints, so they preserve free sheaves of modules;
  -- the functors are rebound with their types as functors between categories of sheaves of
  -- modules, where the colimit-preservation instances are sought.
  let P : SheafOfModules.{u} (Spec (.of (Localization.Away r))).ringCatSheaf ⥤
      SheafOfModules.{u} (U : Scheme.{u}).ringCatSheaf := Scheme.Modules.pullback e.hom
  let F : SheafOfModules.{u} (U : Scheme.{u}).ringCatSheaf ⥤
      SheafOfModules.{u} ((Spec R).ringCatSheaf.over U) := E.inverse
  have : Limits.PreservesColimitsOfShape (Discrete ι) P :=
    (Scheme.Modules.pullbackPushforwardAdjunction e.hom).leftAdjoint_preservesColimits
      |>.preservesColimitsOfShape
  have : Limits.PreservesColimitsOfShape (Discrete ι) F :=
    E.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  E.unitIso.app _ ≪≫ E.inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).app N ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app N ≪≫
    (Scheme.Modules.pullbackCongr (basicOpenIsoSpecAway_hom_SpecMap r).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp e.hom (Spec.map φ)).app N).symm ≪≫
    P.mapIso ((tildeFunctorCompPullbackIso φ).app M ≪≫
      (tilde.functor _).mapIso (M.extendScalarsLocalizationIso _ ≪≫
        b.repr.toModuleIso) ≪≫ tildeFinsupp ι) ≪≫
    (SheafOfModules.mapFreeIso P ι (Scheme.Modules.pullbackObjUnitIso e.hom).symm).symm) ≪≫
  (SheafOfModules.mapFreeIso F ι (E.unitIso.app _)).symm

/-- The sheaf associated with a finitely generated projective `R`-module is a finite locally free
`𝒪_{Spec R}`-module. -/
theorem isFiniteLocallyFree_tilde [Module.Finite R M] [Module.Projective R M] :
    Scheme.Modules.isFiniteLocallyFree (Spec R) (tilde M) := by
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  -- Every prime `p` has a basic open neighbourhood `D(r)` on which `M_r` is free of finite rank:
  -- `M_p` is free since `M` is projective, and a finite basis of `M_p` spreads out to some `M_r`.
  have hbasis (p : PrimeSpectrum R) : ∃ r ∉ p.asIdeal, ∃ (ι : Type u) (_ : Finite ι),
      Nonempty (Module.Basis ι (Localization.Away r) (LocalizedModule.Away r M)) := by
    have : Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M) :=
      Set.eq_univ_iff_forall.mp (Module.freeLocus_eq_univ_iff.mpr inferInstance) p
    obtain ⟨r, hr, b, -⟩ := Module.FinitePresentation.exists_basis_localizedModule_powers
      p.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ M) (Localization.AtPrime p.asIdeal)
      (Module.Free.chooseBasis (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl M))
    exact ⟨r, hr, _, inferInstance, ⟨b⟩⟩
  choose r hr ι _ b using hbasis
  let U (p : PrimeSpectrum R) : (Spec R).Opens := PrimeSpectrum.basicOpen (r p)
  have hU : (Opens.grothendieckTopology (Spec R)).CoversTop U := by
    rw [Opens.coversTop_iff]
    exact .mk <| top_le_iff.mp fun p _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hr p⟩
  have h (p : PrimeSpectrum R) : SheafOfModules.isFiniteLocallyFree
      ((Spec R).ringCatSheaf.over (U p)) ((tilde M).over (U p)) :=
    (SheafOfModules.isFiniteLocallyFree ((Spec R).ringCatSheaf.over (U p))).prop_of_iso
      (overBasicOpenIsoFree M (r p) (b p).some).symm
      (TauCeti.SheafOfModules.isFiniteLocallyFree_free (ι p))
  have (p : PrimeSpectrum R) : ((tilde M).over (U p)).IsLocallyFree := (h p).1
  have (p : PrimeSpectrum R) : ((tilde M).over (U p)).IsFinitePresentation := (h p).2
  exact ⟨SheafOfModules.IsLocallyFree.of_coversTop (M := tilde M) U hU,
    SheafOfModules.IsFinitePresentation.of_coversTop (tilde M) U hU⟩

end FiniteLocallyFree

section Extensionality

variable {R : CommRingCat.{u}}

/-- Two morphisms out of `M~` agree as soon as they agree on the global sections coming from
`M`. -/
theorem tilde_hom_ext {M : ModuleCat.{u} R} {N : (Spec R).Modules}
    {f g : (tilde.functor R).obj M ⟶ N}
    (h : ∀ m : M, f.val.app (.op ⊤) (tilde.toOpen M ⊤ m) = g.val.app (.op ⊤) (tilde.toOpen M ⊤ m)) :
    f = g := by
  -- A morphism `M~ ⟶ N` is determined by its adjoint `M → Γ(N)`, its composite with `M → Γ(M~)`.
  apply ((tilde.adjunction (R := R)).homEquiv _ _).injective
  ext m
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  exact h m

/-- **Global sections are fully faithful on quasi-coherent modules on an affine scheme.** A
morphism from a quasi-coherent `𝒪_{Spec R}`-module `M ≅ Γ(M)~` to any `𝒪_{Spec R}`-module `N` is
the same as an `R`-linear map `Γ(M) ⟶ Γ(N)`, by the tilde/global-sections adjunction. -/
theorem _root_.AlgebraicGeometry.Scheme.Modules.moduleSpecΓFunctor_map_bijective
    (M N : (Spec R).Modules) [M.IsQuasicoherent] :
    Function.Bijective (moduleSpecΓFunctor.map : (M ⟶ N) → _) := by
  let ε := (tilde.adjunction (R := R)).counit.app M
  have : IsIso ε := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  -- `Γ(f)` is the adjoint of `ε ≫ f`, by the triangle identity `η_{Γ(M)} ≫ Γ(ε) = 𝟙`.
  have h : (moduleSpecΓFunctor.map : (M ⟶ N) → _) =
      (tilde.adjunction.homEquiv _ _) ∘ fun f ↦ ε ≫ f := by
    funext f
    simp [ε, Adjunction.homEquiv_unit]
  rw [h]
  exact (Equiv.bijective _).comp
    ⟨fun _ _ hfg ↦ (cancel_epi ε).1 hfg, fun g ↦ ⟨inv ε ≫ g, IsIso.hom_inv_id_assoc ε g⟩⟩

end Extensionality

section GlobalSections

/-- The section of the unit of an affine ring is the unit over every open. -/
-- Match the section before simp normalizes the arguments of `tilde.toOpen`.
@[simp↓]
theorem tilde_toOpen_one (A : CommRingCat.{u}) (U : (Spec A).Opens) :
    tilde.toOpen (ModuleCat.of A A) U (1 : A) = (1 : Γ(Spec A, U)) :=
  -- At a point, tilde.toOpen evaluates via StructureSheaf.toOpenₗ and the inverse of
  -- modulesSpecToSheafIso. For the ring as its own module the resulting LocalizedModule.mk
  -- of 1 over 1 is definitionally Localization.mk 1 1.
  Subtype.ext (funext fun _ ↦ Localization.mk_one)

/-- The section of `A~` over `U` given by an element `r` of an affine ring `A` is the restriction
to `U` of the global function `r` on `Spec A`. -/
theorem tilde_toOpen_self (A : CommRingCat.{u}) (U : (Spec A).Opens) (r : A) :
    tilde.toOpen (ModuleCat.of A A) U r =
      (Spec A).presheaf.map U.leTop.op ((Scheme.ΓSpecIso A).inv r) := by
  have h := (tilde.toOpen (ModuleCat.of A A) U).hom.map_smul r (1 : A)
  rw [smul_eq_mul, mul_one] at h
  refine h.trans ((Scheme.Modules.smul_Spec_def (M := tilde (ModuleCat.of A A)) r _).trans ?_)
  rw [tilde_toOpen_one]
  -- The sections of `A~` over `U` are by definition the functions on `U`, on which `Γ(Spec A, U)`
  -- acts by multiplication, so `mul_one` is applied as a term.
  exact mul_one ((Spec A).presheaf.map U.leTop.op ((Scheme.ΓSpecIso A).inv r))

variable {R : CommRingCat.{u}}

/-- The global sections of `M~` as an `R`-linear map `M → Γ(M~, ⊤)`: Mathlib's `tilde.toOpen M ⊤`,
with codomain the sections `Γ(M~, ⊤)` of `M~` as a sheaf of modules, which are a
`Γ(Spec R, ⊤)`-module. -/
noncomputable abbrev _root_.AlgebraicGeometry.tildeToTop (M : ModuleCat.{u} R) :
    M →ₗ[R] Γ(tilde M, ⊤) :=
  (tilde.toOpen M ⊤).hom

/-- `M → Γ(M~, ⊤)` exhibits `Γ(M~, ⊤)` as the base change of `M` along `R ≅ Γ(Spec R, ⊤)`. -/
theorem _root_.AlgebraicGeometry.isBaseChange_tildeToTop (M : ModuleCat.{u} R) :
    IsBaseChange Γ(Spec R, ⊤) (tildeToTop M) :=
  IsBaseChange.of_surjective_algebraMap bijective_algebraMap_Spec_top.surjective
    (ConcreteCategory.bijective_of_isIso (tilde.toOpen M ⊤))

/-- The global sections functor `moduleSpecΓFunctor` evaluates a morphism of modules on `Spec R`
on the sections over `⊤`. -/
@[simp]
theorem _root_.AlgebraicGeometry.moduleSpecΓFunctor_map_apply {M N : (Spec R).Modules}
    (f : M ⟶ N) (x : moduleSpecΓFunctor.obj M) : moduleSpecΓFunctor.map f x = f.app ⊤ x :=
  (rfl)

/-- On `M~`, the morphism induced by multiplication by `r` on `M` is multiplication by the global
function `r`. -/
theorem tilde_map_smul_id (M : ModuleCat.{u} R) (r : R) :
    tilde.map (r • 𝟙 M) = (tilde M).globalSectionsSmul ((Scheme.ΓSpecIso R).inv r) := by
  refine tilde_hom_ext fun m ↦ ?_
  refine (tilde_map_val_app_toOpen (r • 𝟙 M) ⊤ m).trans ?_
  simp only [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    _root_.map_smul]
  refine Eq.trans ?_ (Scheme.Modules.globalSectionsSmul_app_top_apply (tilde M) _ _).symm
  rw [Scheme.ΓSpecIso_inv]
  -- the sections of `M~` over `⊤` carry Mathlib's scalar tower `R → Γ(Spec R, ⊤) → Γ(M~, ⊤)`;
  -- naming the section type `Γ(tilde M, ⊤)` lets instance search find it
  exact (algebraMap_smul (M := Γ(tilde M, ⊤)) Γ(Spec R, ⊤) r _).symm

end GlobalSections

/-- At a sheaf of modules on an affine scheme, the adjunction counit is the canonical map from
its associated sheaf of global sections. -/
@[simp]
lemma tilde_adjunction_counit_app {R : CommRingCat.{u}} (E : (Spec R).Modules) :
    (tilde.adjunction (R := R)).counit.app E = E.fromTildeΓ := (rfl)

end

end AlgebraicGeometry

end TauCeti
