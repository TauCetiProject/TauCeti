/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.ArtinRees
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.Algebra.Homology.Embedding.Extend
import TauCeti.Algebra.Homology.ModuleCat.QuasiIso

/-!
# Lifting Čech cocycles and global sections from infinitesimal neighbourhoods

Let `R` be a Noetherian ring, `I` an ideal, `X` a scheme over `R` and `M` a quasi-coherent sheaf on
`X` with `R`-flat stalks and finitely generated cohomology, for instance a coherent sheaf flat over
`R` on a proper scheme. Fix a finite cover `U` of `X` with affine nonempty finite
intersections. There is `c` such that for every `n > c`:

* every degree-zero cocycle of the Čech complex `R ⧸ I ^ n ⊗_R Č(U, M)` agrees, modulo the image
  of `I`, with the reduction of a degree-zero cocycle of `Č(U, M)`
  (`TauCeti.AlgebraicGeometry.exists_forall_exists_d_eq_zero_and_sub_oneTmul_mem`);
* consequently, every global section `t` of the pullback of `M` to the base change
  `Y = X ×_R (R ⧸ I ^ n)` agrees, modulo the image of `I`, with the pullback of a global section
  of `M` on each member `g⁻¹ U i` of the pulled-back cover
  (`TauCeti.AlgebraicGeometry.exists_forall_sub_pullbackSectionsLE_mem`).

The proof applies the Artin–Rees lemma for two-term complexes
(`TauCeti.ArtinRees.exists_forall_exists_sub_oneTmul_mem`) to the degree-zero differential of a
finite projective complex computing the cohomology of every base change of `M`
(`TauCeti.AlgebraicGeometry.exists_finite_projective_complex_cohomology_pullback`), and transports
the result to `Y` along the base change isomorphism of Čech complexes
(`TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso`).

## References

* D. Mumford, *Abelian Varieties*, §5 (the complex computing the cohomology of all base changes).
* R. Hartshorne, *Algebraic Geometry*, III.11 (the theorem on formal functions) and III.12.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape Opposite TopologicalSpace
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Degree-zero Čech cocycles modulo `I ^ n`.** Let `M` be a quasi-coherent sheaf with `R`-flat
stalks and finitely generated cohomology on a scheme `X` over a Noetherian ring `R`, and `U` a
finite cover of `X` with affine finite intersections. There is `c` such that for every `n > c`,
every degree-zero cocycle of `R ⧸ I ^ n ⊗_R Č(U, M)` agrees modulo `I` with the reduction of a
degree-zero cocycle of `Č(U, M)`. -/
theorem exists_forall_exists_d_eq_zero_and_sub_oneTmul_mem [IsNoetherianRing R] (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) {ι : Type u} [Finite ι]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n →
      ∀ z, (ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).map
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).d 0 1) z = 0 →
      ∃ x, ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).d 0 1 x = 0 ∧
        z - ModuleCat.ExtendScalars.oneTmul (algebraMap R (R ⧸ I ^ n)) _ x ∈
          (I.map (algebraMap R (R ⧸ I ^ n)) • ⊤ :
            Submodule (R ⧸ I ^ n) ((ModuleCat.extendScalars (algebraMap R (R ⧸ I ^ n))).obj
              (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)).X 0))) := by
  -- Apply Artin–Rees to a finite projective complex computing the cohomology of every base change,
  -- built from the ordered Čech complex for an arbitrary order on `ι`.
  let : LinearOrder ι := LinearOrder.lift' _ (Finite.equivFin ι).injective
  obtain ⟨K, ψ, -, -, hP, -, hψ', -⟩ :=
    exists_finite_projective_complex_cohomology_pullback U M hU hcover hM hfin
  let C := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor R).obj M)
  let C' : CochainComplex (ModuleCat R) ℤ := C.extend embeddingUpNat
  let θ := orderedCechComplexToExtend R U M
  let φ := ψ ≫ θ
  let e₀ := C.extendXIso embeddingUpNat (embeddingUpNat_f 0)
  let e₁ := C.extendXIso embeddingUpNat (embeddingUpNat_f 1)
  have he : C'.d 0 1 ≫ e₁.hom = e₀.hom ≫ C.d 0 1 :=
    C.extend_d_comp_extendXIso_hom embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1)
  have he' : e₀.inv ≫ C'.d 0 1 = C.d 0 1 ≫ e₁.inv :=
    (Iso.inv_comp_eq _).2 (C.extend_d_eq embeddingUpNat (embeddingUpNat_f 0) (embeddingUpNat_f 1))
  have hcomm : (φ.f 0 ≫ e₀.hom) ≫ C.d 0 1 = K.d 0 1 ≫ φ.f 1 ≫ e₁.hom := by
    rw [Category.assoc, ← he, ← Category.assoc, φ.comm, Category.assoc]
  have := (hP 1).1
  obtain ⟨c, hc⟩ := TauCeti.ArtinRees.exists_forall_exists_sub_oneTmul_mem I (K.d 0 1) (C.d 0 1)
    (φ.f 0 ≫ e₀.hom) (φ.f 1 ≫ e₁.hom) hcomm
  refine ⟨c, fun n hn ↦ hc n hn fun z hz ↦ ?_⟩
  -- Degree-zero cohomology of `R ⧸ I ^ n ⊗ K` maps onto that of `R ⧸ I ^ n ⊗ C'`.
  let F := ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk (I ^ n))
  let Fₗ := F.mapHomologicalComplex (.up ℤ)
  have : QuasiIso (Fₗ.map ψ) := hψ' _ (Ideal.Quotient.mk (I ^ n))
  have : QuasiIso (Fₗ.map θ) := homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map θ
      (homotopyEquivalences_orderedCechComplexToExtend R U M))
  have : QuasiIso (Fₗ.map φ) := by
    rw [Functor.map_comp]
    infer_instance
  have hz' : F.map (C'.d 0 1) (F.map e₀.inv z) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, he', F.map_comp, ConcreteCategory.comp_apply,
      hz, map_zero]
  -- The differential into degree zero of `R ⧸ I ^ n ⊗ C'` vanishes, so cocycles lift exactly.
  have hd : (Fₗ.obj C').d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d,
      (C'.isZero_of_isStrictlyGE 0 (-1) (by simp)).eq_of_src (C'.d (-1) 0) 0, F.map_zero]
  obtain ⟨p, hp, b, hb⟩ := ((HomologicalComplex.moduleCat_quasiIsoAt_iff (Fₗ.map φ) (n := 0)
    (p := -1) (m := 1) (by simp) (by simp)).1 inferInstance).1 _ hz'
  have h0 : (Fₗ.obj C').d (-1) 0 b = 0 := by
    simp only [hd, ModuleCat.hom_zero, LinearMap.zero_apply]
  have hpz : F.map (φ.f 0) p = F.map e₀.inv z := (sub_eq_zero.1 (hb.symm.trans h0)).symm
  refine ⟨p, hp, ?_⟩
  rw [F.map_comp, ConcreteCategory.comp_apply, hpz, ← ConcreteCategory.comp_apply, ← F.map_comp,
    e₀.inv_hom_id, F.map_id, ConcreteCategory.id_apply]

/-- **Global sections modulo `I ^ n`, up to `I`.** Let `M` be a quasi-coherent sheaf with `R`-flat
stalks and finitely generated cohomology on a scheme `X` over a Noetherian ring `R`, and `U` a
finite cover of `X` with affine finite intersections. There is `c` such that for every `n > c` and
every global section `t` of the pullback of `M` to `Y = X ×_R R ⧸ I ^ n`, some global section `s`
of `M` satisfies: on each member `g⁻¹ U i` of the pulled-back cover, `t - g^* s` restricts to an
element of `I • Γ(g^* M, g⁻¹ U i)`. -/
theorem exists_forall_sub_pullbackSectionsLE_mem [IsNoetherianRing R] (M : X.Modules)
    [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (hfin : ∀ n, Module.Finite R (Cohomology M n)) {ι : Type u} [Finite ι]
    (U : ι → X.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, c < n → ∀ {Y : Scheme.{u}} [Y.Over (Spec (.of (R ⧸ I ^ n)))]
      {g : Y ⟶ X} (_ : IsPullback g (Y ↘ Spec (.of (R ⧸ I ^ n))) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ n)))))
      (t : Γ((Scheme.Modules.pullback g).obj M, ⊤)), ∃ s : Γ(M, ⊤), ∀ i : ι,
        ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE le_top : g ⁻¹ᵁ U i ⟶ ⊤).op
            (t - g.pullbackSectionsLE M ⊤ ⊤ g.preimage_top.ge s) ∈
          (I.map (algebraMap R (R ⧸ I ^ n)) • ⊤ : Submodule (R ⧸ I ^ n)
            (((sectionsBasePresheafFunctor (R ⧸ I ^ n)).obj
              ((Scheme.Modules.pullback g).obj M)).obj (op (g ⁻¹ᵁ U i)))) := by
  obtain ⟨c, hc⟩ := exists_forall_exists_d_eq_zero_and_sub_oneTmul_mem M hM hfin U hU hcover I
  refine ⟨c, fun n hn Y _ g H t ↦ ?_⟩
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R (R ⧸ I ^ n))
  let P := (sectionsBasePresheafFunctor R).obj M
  let Q := (sectionsBasePresheafFunctor (R ⧸ I ^ n)).obj ((Scheme.Modules.pullback g).obj M)
  let V : ι → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let C := (cechComplexFunctor U).obj P
  let D := (cechComplexFunctor V).obj Q
  let e := cechComplexBaseChangeIso H U M hU
  let ε := cechAugmentation₀ V isTerminalTop Q
  -- Transport the cocycle `ε t` of `Y` to a cocycle of `R ⧸ I ^ n ⊗ Č(U, M)`.
  have ha : D.d 0 1 (ε t) = 0 :=
    ConcreteCategory.congr_hom (cechAugmentation₀_comp_d V isTerminalTop Q) t
  have hz : F.map (C.d 0 1) (e.inv.f 0 (ε t)) = 0 :=
    (ConcreteCategory.congr_hom (e.inv.comm 0 1) (ε t)).trans
      ((congrArg (ConcreteCategory.hom (e.inv.f 1)) ha).trans (map_zero _))
  obtain ⟨x, hx, hxz⟩ := hc n hn _ hz
  -- The cocycle `x` is the augmentation of a global section `s` of `M`.
  let S := ShortComplex.mk _ _ (cechAugmentation₀_comp_d U isTerminalTop P)
  have : IsIso (kernel.lift S.g S.f S.zero) :=
    isIso_kernelLift_cechAugmentation₀_of_coversTop U isTerminalTop
      ((Opens.coversTop_iff X U).2 hcover) ⟨P, isSheaf_sectionsBasePresheafFunctor_obj R M⟩
  obtain ⟨s, rfl⟩ := S.moduleCat_exact_iff.mp (S.exact_iff_epi_kernel_lift.mpr inferInstance) x hx
  refine ⟨s, fun i ↦ ?_⟩
  -- Back on `Y`, `e` sends the difference `z - 1 ⊗ x` to `ε t - ε (g^* s)`.
  have he : e.hom.f 0 (e.inv.f 0 (ε t)) = ε t := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, e.inv_hom_id,
      HomologicalComplex.id_f, ConcreteCategory.id_apply]
  let N₀ : Submodule (R ⧸ I ^ n) (D.X 0) := I.map (algebraMap R (R ⧸ I ^ n)) • ⊤
  have h₁ := Submodule.smul_top_le_comap_smul_top _ (e.hom.f 0).hom hxz
  rw [Submodule.mem_comap, map_sub, he,
    cechComplexBaseChangeIso_hom_f_zero_oneTmul H U M hU s] at h₁
  replace h₁ := (congrArg (· ∈ N₀) (map_sub ε.hom _ _)).mpr h₁
  -- Reading a degree-zero cochain on the member `g⁻¹ U i` of the cover recovers the restriction
  -- of a global section.
  let ρ : D.X 0 ⟶ Q.obj (op (V i)) :=
    Pi.π (fun b : Fin 1 → ι ↦ Q.obj (op (∏ᶜ fun j ↦ V (b j)))) (fun _ ↦ i) ≫
      Q.map (Pi.lift fun _ ↦ 𝟙 (V i)).op
  have hρ : ε ≫ ρ = Q.map (homOfLE le_top : V i ⟶ ⊤).op :=
    (cechAugmentation₀_comp_π_assoc V isTerminalTop Q (fun _ ↦ i) _).trans <|
      (Q.map_comp _ _).symm.trans (Q.congr_map (Subsingleton.elim _ _))
  have h₂ := Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top _ ρ.hom h₁)
  rw [← ConcreteCategory.comp_apply, hρ] at h₂
  -- `Q.map` restricts sections as the presheaf of `g^* M` does.
  exact (congrArg (· ∈ _) (sectionsBasePresheafFunctor_obj_map_hom_apply _ _ _ _)).mp h₂

end TauCeti.AlgebraicGeometry
