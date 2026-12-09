/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
public import TauCeti.Algebra.Category.ModuleCat.Kernels
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.RingTheory.Ideal.ArtinRees
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso

/-!
# Line bundles trivial on infinitesimal neighbourhoods

Let `R` be a Noetherian ring, `I` an ideal of `R` contained in its Jacobson radical (for instance
the maximal ideal of a local ring), and `X` a scheme proper over `Spec R`. A line bundle `L` on
`X` that is flat over `R` and trivial on the infinitesimal neighbourhoods `X ×_R (R ⧸ I ^ n)` of
the closed fibre is trivial. More precisely, there is a single `n`, depending on `L`, such that
triviality on `X ×_R (R ⧸ I ^ n)` already implies triviality of `L`.

This is the step of the theorem of the cube which passes from the Artinian rings `R ⧸ m ^ n` to a
neighbourhood of a point (Mumford, §10): a nowhere vanishing section on `X ×_R (R ⧸ I ^ n)` is
congruent modulo `I` to the pullback of a global section `s` of `L`, by the Artin–Rees lemma on a
finite complex of projective modules computing the cohomology of every base change of `L`. Then
`s` vanishes nowhere on `X ×_R (R ⧸ I)`, and since `X` is universally closed over `R` and `I` lies
in the Jacobson radical, the closed set where `s` vanishes is empty.

## Main results

* `TauCeti.AlgebraicGeometry.exists_mk_eq_one_of_pullback_mk_eq_one`: there is `n` such that a
  line bundle trivial on `X ×_R (R ⧸ I ^ n)` is trivial;
* `TauCeti.AlgebraicGeometry.mk_eq_one_of_forall_pullback_mk_eq_one`: a line bundle trivial on
  every `X ×_R (R ⧸ I ^ n)` is trivial;
* `TauCeti.AlgebraicGeometry.nonvanishingLocus_eq_bot_of_mem_smul_top`: a section of an invertible
  sheaf lying in `J • Γ(N, W)` for an ideal `J` of nilpotent elements of the base vanishes
  everywhere;
* `TauCeti.AlgebraicGeometry.eq_top_of_forall_pullback_fst_mem`: on a scheme universally closed
  over `Spec R`, an open set containing the fibre over `V(J)`, for `J` in the Jacobson radical,
  is everything.

## References

* D. Mumford, *Abelian Varieties*, §5 (the complex computing the cohomology of all base changes)
  and §10 (the theorem of the cube).
* R. Hartshorne, *Algebraic Geometry*, III.12 (cohomology and base change).
* [Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4) (the theorem of the
  cube).
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape Opposite TopologicalSpace
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped ChangeOfRings

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R]

section Algebra

variable (J : Ideal R) {M : ModuleCat.{u} R}

/-- The element `1 ⊗ m` of the extension of scalars of `M` along `R → R ⧸ J`. -/
private noncomputable def oneTmul (m : M) :
    (ModuleCat.extendScalars (algebraMap R (R ⧸ J))).obj M :=
  (1 : R ⧸ J) ⊗ₜ[R, algebraMap R (R ⧸ J)] m

private lemma oneTmul_add (m m' : M) : oneTmul J (m + m') = oneTmul J m + oneTmul J m' :=
  TensorProduct.tmul_add _ _ _

private lemma oneTmul_sub (m m' : M) : oneTmul J (m - m') = oneTmul J m - oneTmul J m' :=
  TensorProduct.tmul_sub _ _ _

private lemma map_oneTmul {N : ModuleCat.{u} R} (f : M ⟶ N) (m : M) :
    (ModuleCat.extendScalars (algebraMap R (R ⧸ J))).map f (oneTmul J m) = oneTmul J (f m) :=
  rfl

/-- Every element of the extension of scalars of `M` along `R → R ⧸ J` has the form `1 ⊗ m`. -/
private lemma exists_oneTmul_eq (z : (ModuleCat.extendScalars (algebraMap R (R ⧸ J))).obj M) :
    ∃ m : M, oneTmul J m = z := by
  let e := Ideal.extendScalarsMkEquivQuotSMul J M
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (e z)
  refine ⟨m, e.injective ?_⟩
  have h := Ideal.extendScalarsMkEquivQuotSMul_mk_tmul J M 1 m
  rw [one_smul] at h
  exact h.trans hm

/-- An element `m` of `M` becomes zero after extension of scalars along `R → R ⧸ J` exactly when
it lies in `J • M`. -/
private lemma oneTmul_eq_zero_iff (m : M) :
    oneTmul J m = 0 ↔ m ∈ (J • ⊤ : Submodule R M) := by
  have h := Ideal.extendScalarsMkEquivQuotSMul_mk_tmul J M 1 m
  rw [one_smul] at h
  rw [← Submodule.Quotient.mk_eq_zero, ← h]
  exact (LinearEquiv.map_eq_zero_iff _).symm

/-- Scalars from `R` act on `1 ⊗ m` through `R → R ⧸ J`. -/
private lemma algebraMap_smul_oneTmul (a : R) (m : M) :
    algebraMap R (R ⧸ J) a • oneTmul J m = oneTmul J (a • m) := by
  refine (ModuleCat.ExtendScalars.smul_tmul (algebraMap R (R ⧸ J)) _ _ m).trans ?_
  exact TensorProduct.smul_tmul (R := R) (M := (ModuleCat.restrictScalars
    (algebraMap R (R ⧸ J))).obj (ModuleCat.of (R ⧸ J) (R ⧸ J))) a (1 : R ⧸ J) m

/-- For `m ∈ I • M`, the element `1 ⊗ m` of the extension of scalars along `R → R ⧸ J` lies in
the image of `I` times the whole module. -/
private lemma oneTmul_mem_map_smul_top {I : Ideal R} {m : M}
    (hm : m ∈ (I • ⊤ : Submodule R M)) :
    oneTmul J m ∈ (I.map (algebraMap R (R ⧸ J)) • ⊤ :
      Submodule (R ⧸ J) ((ModuleCat.extendScalars (algebraMap R (R ⧸ J))).obj M)) := by
  refine Submodule.smul_induction_on hm (fun a ha m _ ↦ ?_) fun m m' hm hm' ↦ ?_
  · rw [← algebraMap_smul_oneTmul]
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial
  · rw [oneTmul_add]
    exact add_mem hm hm'

/-- **Artin–Rees for a two-term complex.** Let `dP : P₀ ⟶ P₁` be a map to a finite module over
a Noetherian ring and `φ` a morphism from it to another two-term complex `dC : C₀ ⟶ C₁`. There is
`c` such that for every `n > c` the following holds, provided `φ` induces a surjection from the
kernel of `dP` to that of `dC` after extension of scalars to `R ⧸ I ^ n`: every element of the
kernel of `dC` modulo `I ^ n` agrees, modulo `I`, with the reduction of an element of the kernel
of `dC`. -/
private theorem exists_forall_exists_sub_oneTmul_mem [IsNoetherianRing R] (I : Ideal R)
    {P₀ P₁ C₀ C₁ : ModuleCat.{u} R} [Module.Finite R P₁] (dP : P₀ ⟶ P₁) (dC : C₀ ⟶ C₁)
    (φ₀ : P₀ ⟶ C₀) (φ₁ : P₁ ⟶ C₁) (w : φ₀ ≫ dC = dP ≫ φ₁) :
    ∃ c : ℕ, ∀ n : ℕ, c < n →
      (∀ z, (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map dC z = 0 →
        ∃ p, (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map dP p = 0 ∧
          (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map φ₀ p = z) →
      ∀ z, (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map dC z = 0 →
        ∃ x : C₀, dC x = 0 ∧ z - oneTmul (I ^ n) x ∈ (I.map (algebraMap R (R ⧸ I ^ n)) • ⊤ :
          Submodule (R ⧸ I ^ n)
            ((ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).obj C₀)) := by
  obtain ⟨k, hk⟩ := TauCeti.ArtinRees.exists_controlled_lift I (LinearMap.range dP.hom)
  refine ⟨k, fun n hn hsurj z hz ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := hsurj z hz
  obtain ⟨y, rfl⟩ := exists_oneTmul_eq _ p
  rw [map_oneTmul, oneTmul_eq_zero_iff] at hp
  -- `dP y` lies in `I ^ n • P₁ ⊆ I ^ (1 + k) • P₁`, so it is `dP u` for some `u ∈ I • P₀`.
  have hy : dP y ∈ (I ^ (1 + k) • ⊤ : Submodule R P₁) :=
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) hp
  obtain ⟨u, hu, hdu⟩ := hk dP.hom.rangeRestrict dP.hom.surjective_rangeRestrict 1
    ⟨dP y, LinearMap.mem_range_self _ _⟩ hy
  rw [pow_one] at hu
  have hdu' : dP u = dP y := congrArg Subtype.val hdu
  refine ⟨φ₀ (y - u), ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, w, ConcreteCategory.comp_apply, map_sub, hdu', sub_self,
      map_zero]
  · rw [map_oneTmul, map_sub, oneTmul_sub, sub_sub_cancel]
    exact oneTmul_mem_map_smul_top _ (Submodule.smul_top_le_comap_smul_top I φ₀.hom hu)

end Algebra

/-- **Degree-zero cocycles under a quasi-isomorphism.** Let `φ : K ⟶ L` be a map of cochain
complexes of `R`-modules concentrated in nonnegative degrees, and `F` an additive functor to
`S`-modules such that `F` applied to `φ` is a quasi-isomorphism. Every degree-zero cocycle of
`F L` is the image of a degree-zero cocycle of `F K`. -/
private lemma exists_map_d_zero_one_eq_zero_of_quasiIso {S : Type u} [Ring S]
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} S) [F.Additive]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0] (φ : K ⟶ L)
    [QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map φ)] (z : F.obj (L.X 0))
    (hz : F.map (L.d 0 1) z = 0) : ∃ p, F.map (K.d 0 1) p = 0 ∧ F.map (φ.f 0) p = z := by
  have hK : ((F.mapHomologicalComplex (.up ℤ)).obj K).d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d,
      (K.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src (K.d (-1) 0) 0, F.map_zero]
  have hL : ((F.mapHomologicalComplex (.up ℤ)).obj L).d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d,
      (L.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src (L.d (-1) 0) 0, F.map_zero]
  have : IsIso (kernel.map (F.map (K.d 0 1)) (F.map (L.d 0 1)) (F.map (φ.f 0)) (F.map (φ.f 1))
      (by rw [← F.map_comp, (φ.comm 0 1).symm, F.map_comp])) :=
    CochainComplex.isIso_kernel_map_d_zero_one_of_quasiIsoAt_zero
      ((F.mapHomologicalComplex (.up ℤ)).map φ) hK hL
  -- `kernel.map` is by definition the lift of `kernel.ι ≫ F.map (φ.f 0)` to the target kernel.
  obtain ⟨p, hp⟩ := ModuleCat.exists_apply_eq_of_isIso_kernelLift (F.map (L.d 0 1))
    (kernel.ι (F.map (K.d 0 1)) ≫ F.map (φ.f 0)) _ _ hz
  exact ⟨kernel.ι (F.map (K.d 0 1)) p,
    ConcreteCategory.congr_hom (kernel.condition (F.map (K.d 0 1))) p, hp⟩

section Cech

variable {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Degree-zero Čech cocycles modulo `I ^ n`.** Let `M` be a quasi-coherent sheaf with `R`-flat
stalks and finitely generated cohomology on a scheme `X` over a Noetherian ring `R`, and `U` a
finite cover of `X` with affine finite intersections. There is `c` such that for every `n > c`,
every degree-zero cocycle of `R ⧸ I ^ n ⊗_R Č(U, M)` agrees modulo `I` with the reduction of a
degree-zero cocycle of `Č(U, M)`. -/
private lemma exists_forall_cechComplex_d_zero_one [IsNoetherianRing R] (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n →
      ∀ z, (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).d 0 1) z = 0 →
      ∃ x, ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).d 0 1 x = 0 ∧
        z - oneTmul (I ^ n) x ∈ (I.map (algebraMap R (R ⧸ I ^ n)) • ⊤ :
          Submodule (R ⧸ I ^ n) ((ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).obj
            (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0))) := by
  -- Apply Artin–Rees to a finite projective complex computing the cohomology of every base change.
  obtain ⟨K, ψ, hK, -, hP, -, hψ', -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  let P := (sectionsBasePresheafFunctor R).obj M
  let C := (cechComplexFunctor U).obj P
  let C' : CochainComplex (ModuleCat R) ℤ := C.extend embeddingUpNat
  let E := strictMonoCechComplexHomotopyEquiv U P
  let θ : orderedCechComplex R U M ⟶ C' := HomologicalComplex.extendMap E.inv embeddingUpNat
  have hθ : HomologicalComplex.homotopyEquivalences (ModuleCat R) (.up ℤ) θ :=
    (HomologicalComplex.homotopyEquivalences_extendMap_iff E.inv embeddingUpNat).2
      ⟨E.symm, rfl⟩
  let φ := ψ ≫ θ
  let e₀ := C.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := C.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have he : C'.d 0 1 ≫ e₁.hom = e₀.hom ≫ C.d 0 1 := by
    have hd : C'.d 0 1 = e₀.hom ≫ C.d 0 1 ≫ e₁.inv :=
      HomologicalComplex.extend_d_eq C _ (embeddingUpNat_f 0) (embeddingUpNat_f 1)
    rw [hd, Category.assoc, Category.assoc, e₁.inv_hom_id, Category.comp_id]
  have hcomm : (φ.f 0 ≫ e₀.hom) ≫ C.d 0 1 = K.d 0 1 ≫ φ.f 1 ≫ e₁.hom := by
    rw [Category.assoc, ← he, ← Category.assoc, φ.comm, Category.assoc]
  have := (hP 1).1
  obtain ⟨c, hc⟩ := exists_forall_exists_sub_oneTmul_mem I (K.d 0 1) (C.d 0 1)
    (φ.f 0 ≫ e₀.hom) (φ.f 1 ≫ e₁.hom) hcomm
  refine ⟨c, fun n hn ↦ hc n hn fun z hz ↦ ?_⟩
  -- Degree-zero cohomology of `R ⧸ I ^ n ⊗ K` maps onto that of `R ⧸ I ^ n ⊗ C'`.
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R (R ⧸ I ^ n))
  let Fₗ := F.mapHomologicalComplex (.up ℤ)
  have : QuasiIso (Fₗ.map ψ) := hψ' _ (algebraMap R (R ⧸ I ^ n))
  have : QuasiIso (Fₗ.map θ) := homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map θ hθ)
  have : QuasiIso (Fₗ.map φ) := by
    rw [Functor.map_comp]
    infer_instance
  have hz' : F.map (C'.d 0 1) (F.map e₀.inv z) = 0 := by
    have h : e₀.inv ≫ C'.d 0 1 = C.d 0 1 ≫ e₁.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← he, Category.assoc, e₁.hom_inv_id]
      exact (Category.comp_id _).symm
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, h, F.map_comp, ConcreteCategory.comp_apply,
      hz, map_zero]
  obtain ⟨p, hp, hpz⟩ := exists_map_d_zero_one_eq_zero_of_quasiIso F φ _ hz'
  refine ⟨p, hp, ?_⟩
  rw [F.map_comp, ConcreteCategory.comp_apply]
  -- `hpz` is stated for `F.map` of the extended complex `C'`, whose degree-zero term is `C.X 0`
  -- only up to the identification `e₀`.
  erw [hpz]
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, e₀.inv_hom_id, F.map_id,
    ConcreteCategory.id_apply]

/-- On global sections, the base change isomorphism of Čech complexes along `R → R ⧸ J` sends
the reduction of the augmentation of a global section `s` of `M` to the augmentation of its
pullback `g^* s`. -/
private lemma cechComplexBaseChangeIso_hom_f_zero_oneTmul {J : Ideal R} {Y : Scheme.{u}}
    [Y.Over (Spec (.of (R ⧸ J)))] {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of (R ⧸ J)))
      (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))))
    {ι : Type u} [Finite ι] (U : ι → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (s : ((sectionsBasePresheafFunctor R).obj M).obj (op ⊤)) :
    (cechComplexBaseChangeIso H U M hU).hom.f 0
        (oneTmul J
          (cechAugmentation₀ U isTerminalTop ((sectionsBasePresheafFunctor R).obj M) s)) =
      cechAugmentation₀ (fun i ↦ g ⁻¹ᵁ U i) isTerminalTop
        ((sectionsBasePresheafFunctor (R ⧸ J)).obj ((Scheme.Modules.pullback g).obj M))
        (g.pullbackSections M ⊤ s) := by
  have h := ConcreteCategory.congr_hom
    (map_cechAugmentation₀_comp_cechComplexBaseChangeIso_hom_f_zero H U M hU) (oneTmul J s)
  -- The augmentation of `Y` is applied to sections over `g ⁻¹ᵁ ⊤`, which is `⊤` only
  -- definitionally, so the composites are unfolded with `erw`.
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [← map_oneTmul]
  exact h.trans (congrArg _ (extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
    H.toCommSq M (op ⊤) s))

/-- **Global sections modulo `I ^ n`, up to `I`.** Let `M` be a quasi-coherent sheaf with `R`-flat
stalks and finitely generated cohomology on a scheme `X` over a Noetherian ring `R`, and `U` a
finite cover of `X` with affine finite intersections. There is `c` such that for every `n > c` and
every global section `t` of the pullback of `M` to `Y = X ×_R R ⧸ I ^ n`, some global section `s`
of `M` satisfies: on each member of the cover, `t - g^* s` lies in `I • Γ(g^* M, g⁻¹ U i)`. -/
private lemma exists_forall_sub_pullbackSections_mem [IsNoetherianRing R] (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n → ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of (R ⧸ I ^ n)))]
      {g : Y ⟶ X} (_ : IsPullback g (Y ↘ Spec (.of (R ⧸ I ^ n))) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n)))))
      (t : Γ((Scheme.Modules.pullback g).obj M, ⊤)), ∃ s : Γ(M, ⊤), ∀ i : ι,
        -- `g.pullbackSections M ⊤ s` lives over `g ⁻¹ᵁ ⊤`, which is `⊤` only definitionally.
        ((sectionsBasePresheafFunctor (R ⧸ I ^ n)).obj ((Scheme.Modules.pullback g).obj M)).map
          (isTerminalTop.from (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i)).op
            (t - show Γ((Scheme.Modules.pullback g).obj M, ⊤) from
              g.pullbackSections M ⊤ s) ∈
          (I.map (algebraMap R (R ⧸ I ^ n)) • ⊤ : Submodule (R ⧸ I ^ n)
            (((sectionsBasePresheafFunctor (R ⧸ I ^ n)).obj ((Scheme.Modules.pullback g).obj M)).obj
              (op (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i)))) := by
  obtain ⟨c, hc⟩ := exists_forall_cechComplex_d_zero_one M hM hfin U hU hcover I
  refine ⟨c, fun n hn Y _ g H t ↦ ?_⟩
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R (R ⧸ I ^ n))
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor (R ⧸ I ^ n)).obj ((Scheme.Modules.pullback g).obj M)
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj P
  let D := (cechComplexFunctor V).obj Q
  let e := cechComplexBaseChangeIso H U M hU
  let a := cechAugmentation₀ V isTerminalTop Q t
  -- Transport the cocycle `a` of `Y` to a cocycle of `R ⧸ I ^ n ⊗ Č(U, M)`.
  have ha : D.d 0 1 a = 0 :=
    (ConcreteCategory.congr_hom (cechAugmentation₀_comp_d V isTerminalTop Q) t).trans rfl
  have hz : F.map (C.d 0 1) (e.inv.f 0 a) = 0 :=
    (ConcreteCategory.congr_hom (e.inv.comm 0 1) a).trans
      ((congrArg (ConcreteCategory.hom (e.inv.f 1)) ha).trans (map_zero _))
  obtain ⟨x, hx, hxz⟩ := hc n hn _ hz
  have : IsIso (kernel.lift _ (cechAugmentation₀ U isTerminalTop P)
      (cechAugmentation₀_comp_d U isTerminalTop P)) :=
    isIso_kernelLift_cechAugmentation₀_of_coversTop U isTerminalTop
      ((Opens.coversTop_iff X U).2 hcover) ⟨P, isSheaf_sectionsBasePresheafFunctor_obj R M⟩
  obtain ⟨s, rfl⟩ := ModuleCat.exists_apply_eq_of_isIso_kernelLift _
    (cechAugmentation₀ U isTerminalTop P) (cechAugmentation₀_comp_d U isTerminalTop P) x hx
  refine ⟨s, fun i ↦ ?_⟩
  -- Back on `Y`, the difference is `a - g^* s`, read on the member `g⁻¹ U i` of the cover.
  have hs := cechComplexBaseChangeIso_hom_f_zero_oneTmul H U M hU s
  have he : e.hom.f 0 (e.inv.f 0 a) = a := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.inv_hom_id]
    rfl
  have h₁ := Submodule.smul_top_le_comap_smul_top _ (e.hom.f 0).hom hxz
  rw [Submodule.mem_comap, map_sub] at h₁
  -- `h₁` applies the bundled linear map `(e.hom.f 0).hom`, which `rw` does not match with the
  -- coercion of `e.hom.f 0` in `he` and `hs`.
  erw [he, hs] at h₁
  have h₂ := Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top _ (Pi.π
    (fun b : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ V (b j)))) fun _ ↦ i).hom h₁)
  have hπ := ConcreteCategory.congr_hom (cechAugmentation₀_comp_π V isTerminalTop Q fun _ ↦ i)
    (t - show Γ((Scheme.Modules.pullback g).obj M, ⊤) from g.pullbackSections M ⊤ s)
  -- The augmentation of `Y` is applied to sections over `g ⁻¹ᵁ ⊤`, which is `⊤` only
  -- definitionally.
  erw [ConcreteCategory.comp_apply, map_sub] at hπ
  exact hπ ▸ h₂

end Cech

section Nilpotent

/-- **Nilpotent multiples vanish everywhere.** Let `Y` be a scheme over `Spec S` and `J` an ideal
of `S` consisting of nilpotent elements. A section of an invertible sheaf `N` on `Y` lying in
`J • Γ(N, W)` vanishes at every point of `W`. -/
theorem nonvanishingLocus_eq_bot_of_mem_smul_top {S : Type u} [CommRing S] {Y : Scheme.{u}}
    [Y.Over (Spec (.of S))] {N : Y.Modules} [SheafOfModules.isInvertible Y N] {J : Ideal S}
    (hJ : J ≤ nilradical S) {W : Y.Opens} {t : ((sectionsBasePresheafFunctor S).obj N).obj (op W)}
    (ht : t ∈ (J • ⊤ : Submodule S (((sectionsBasePresheafFunctor S).obj N).obj (op W)))) :
    -- The `S`-module of sections over `W` has carrier `Γ(N, W)` by definition.
    N.nonvanishingLocus (show Γ(N, W) from t) = ⊥ := by
  refine Submodule.smul_induction_on ht (fun r hr t _ ↦ ?_) fun t t' h h' ↦ ?_
  · -- By definition `S` acts on sections through `Scheme.baseRingToStructurePresheaf`.
    change N.nonvanishingLocus ((Y.baseRingToStructurePresheaf S).app (op W) r •
      show Γ(N, W) from t) = ⊥
    have hb : Y.basicOpen ((Y.baseRingToStructurePresheaf S).app (op W) r) = ⊥ :=
      Y.basicOpen_eq_bot_of_isNilpotent W _
        ((mem_nilradical.1 (hJ hr)).map ((Y.baseRingToStructurePresheaf S).app (op W)).hom)
    rw [nonvanishingLocus_smul, hb, bot_inf_eq]
  · refine eq_bot_iff.2 fun y hy ↦ ?_
    have hyW := nonvanishingLocus_le _ hy
    rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hyW] at hy
    have h₁ : y ∉ N.nonvanishingLocus (show Γ(N, W) from t) := by rw [h]; exact id
    have h₂ : y ∉ N.nonvanishingLocus (show Γ(N, W) from t') := by rw [h']; exact id
    rw [mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hyW, not_not] at h₁ h₂
    exact hy ((map_add _ (show Γ(N, W) from t) (show Γ(N, W) from t')).trans
      (by rw [h₁, h₂, add_zero]))

end Nilpotent

section Proper

variable {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The image of an ideal `I` in `R ⧸ I ^ n` consists of nilpotent elements. -/
private lemma map_le_nilradical (I : Ideal R) (n : ℕ) :
    I.map (algebraMap R (R ⧸ I ^ n)) ≤ nilradical (R ⧸ I ^ n) := fun r hr ↦ by
  refine ⟨n, ?_⟩
  have h := Ideal.pow_mem_pow hr n
  rwa [← Ideal.map_pow, Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self,
    Ideal.mem_bot] at h

/-- **An open set containing the closed fibre is everything.** Let `X` be universally closed
over `Spec R` and `J` an ideal of `R` contained in the Jacobson radical. An open subset of `X`
containing the image of `X ×_R (R ⧸ J)` is all of `X`. -/
theorem eq_top_of_forall_pullback_fst_mem [UniversallyClosed (X ↘ Spec (.of R))] {J : Ideal R}
    (hJ : J ≤ Ideal.jacobson ⊥) (W : X.Opens) (hW : ∀ y, pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) y ∈ W) : W = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  by_contra hx
  -- Otherwise the image in `Spec R` of the closed complement of `W` contains a closed point,
  -- whose ideal contains `J`, so it lies under a point of `X ×_R (R ⧸ J)`.
  have hZ : IsClosed ((X ↘ Spec (.of R)) '' (W : Set X)ᶜ) :=
    (X ↘ Spec (.of R)).isClosedMap _ W.isOpen.isClosed_compl
  obtain ⟨_, ⟨z, hz, rfl⟩, hm⟩ := hZ.exists_closed_singleton ⟨_, x, hx, rfl⟩
  have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hm
  have hrange (p : PrimeSpectrum R) (hp : J ≤ p.asIdeal) :
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (R ⧸ J))) := by
    rwa [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  obtain ⟨q, hq⟩ : (X ↘ Spec (.of R)) z ∈
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ J)))) :=
    hrange _ (hJ.trans fun _ hr ↦ Ideal.mem_sInf.1 hr ⟨bot_le, hmax⟩)
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback z q hq.symm
  exact hz (hy ▸ hW y)

/-- **A line bundle trivial on a deep enough infinitesimal neighbourhood is trivial.** Let `R` be
a Noetherian ring, `I` an ideal contained in the Jacobson radical of `R`, and `X` a scheme proper
over `Spec R`. For a line bundle `L` on `X` flat over `R` there is an `n` such that, if the
restriction of `L` to `X ×_R (R ⧸ I ^ n)` is trivial, then `L` is trivial. -/
theorem exists_mk_eq_one_of_pullback_mk_eq_one [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x)) :
    ∃ n : ℕ, LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n))))) (LineBundleClass.mk L) = 1 →
        LineBundleClass.mk L = 1 := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.Opens := fun i ↦ (𝒰.f i).opensRange
  let : LinearOrder 𝒰.I₀ := LinearOrder.lift' _ (Finite.equivFin 𝒰.I₀).injective
  have hU (s : Finset 𝒰.I₀) (hs : s.Nonempty) : IsAffineOpen (s.inf U) :=
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f i)
  have hcover : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  obtain ⟨c, hc⟩ := exists_forall_sub_pullbackSections_mem L.obj hL
    (finite_cohomology_of_isProper R L.obj) U hU hcover I
  refine ⟨c + 1, fun h ↦ ?_⟩
  let φ := Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (c + 1))))
  let Y := pullback (X ↘ Spec (.of R)) φ
  let g := pullback.fst (X ↘ Spec (.of R)) φ
  let : Y.Over (Spec (.of (R ⧸ I ^ (c + 1)))) :=
    ⟨pullback.snd _ _⟩
  rw [LineBundleClass.pullback_mk,
    InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top] at h
  obtain ⟨t, ht⟩ : ∃ t : Γ((Scheme.Modules.pullback g).obj L.obj, ⊤),
      ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t = ⊤ := h
  obtain ⟨s, hs⟩ := hc (c + 1) c.lt_succ_self (IsPullback.of_hasPullback _ φ) t
  -- Every point of `X ×_R (R ⧸ I ^ (c + 1))` lies in the nonvanishing locus of `g^* s`.
  have hY (y : Y) : g y ∈ L.obj.nonvanishingLocus s := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover.ge (Set.mem_univ (g y)))
    have hy : y ∈ ∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i :=
      (Pi.lift fun _ ↦ 𝟙 (g ⁻¹ᵁ U i)).le hi
    have h₀ := nonvanishingLocus_eq_bot_of_mem_smul_top (map_le_nilradical I (c + 1)) (hs i)
    have h₁ : y ∉ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
        (t - show Γ((Scheme.Modules.pullback g).obj L.obj, ⊤) from
          g.pullbackSections L.obj ⊤ s) :=
      fun h ↦ by
        have h' : y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
            (((Scheme.Modules.pullback g).obj L.obj).presheaf.map
              (isTerminalTop.from (∏ᶜ fun _ : Fin 1 ↦ g ⁻¹ᵁ U i)).op
              (t - show Γ((Scheme.Modules.pullback g).obj L.obj, ⊤) from
                g.pullbackSections L.obj ⊤ s)) := by
          rw [nonvanishingLocus_map]
          exact ⟨hy, h⟩
        -- `h₀` is stated for the sections of the `R ⧸ I ^ (c + 1)`-module presheaf of `g^* L`.
        erw [h₀] at h'
        exact h'
    have h₂ := mem_nonvanishingLocus_sub (ht.ge (Set.mem_univ y)) h₁
    rw [sub_sub_cancel] at h₂
    -- `g.pullbackSections L.obj ⊤ s` lives over `g ⁻¹ᵁ ⊤`, which is `⊤` only definitionally.
    erw [Scheme.Hom.nonvanishingLocus_pullbackSections] at h₂
    exact h₂
  exact LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s
    (eq_top_of_forall_pullback_fst_mem ((Ideal.pow_le_self c.succ_ne_zero).trans hI) _ hY).ge

/-- **A line bundle trivial on every infinitesimal neighbourhood is trivial.** Let `R` be a
Noetherian ring, `I` an ideal contained in the Jacobson radical of `R`, for instance the maximal
ideal of a local ring, and `X` a scheme proper over `Spec R`. A line bundle `L` on `X` flat over
`R` whose restriction to `X ×_R (R ⧸ I ^ n)` is trivial for every `n` is trivial. -/
theorem mk_eq_one_of_forall_pullback_mk_eq_one [IsNoetherianRing R]
    [IsProper (X ↘ Spec (.of R))] {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    (L : InvertibleSheaf X) (hL : ∀ x : X, Module.Flat R (L.obj.presheaf.stalk x))
    (h : ∀ n : ℕ, LineBundleClass.pullback (pullback.fst (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n))))) (LineBundleClass.mk L) = 1) :
    LineBundleClass.mk L = 1 :=
  (exists_mk_eq_one_of_pullback_mk_eq_one hI L hL).choose_spec (h _)

end Proper

end TauCeti.AlgebraicGeometry
