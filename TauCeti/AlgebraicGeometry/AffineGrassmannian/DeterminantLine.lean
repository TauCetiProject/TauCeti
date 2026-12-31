/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Quotient
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.RingTheory.AffineGrassmannian.Lattice.CoefficientWindow

/-!
# The determinant line on the lattice charts of the loop Grassmannian of `GL_n`

Let `R` be a commutative ring. The chart of pole order `N` of the loop Grassmannian of `GL_n`
(`TauCeti.AffineGrassmannian.latticeChart R n N`) represents the lattices `Λ ⊆ A⸨X⸩ⁿ` with
`X ^ N A⟦X⟧ⁿ ⊆ Λ ⊆ X ^ (-N) A⟦X⟧ⁿ`. The quotients `X ^ (-N) A⟦X⟧ⁿ / Λ` are finite projective over
`A` and glue to a finite locally free sheaf `Q_N` on the chart, the universal quotient
(`TauCeti.AffineGrassmannian.latticeChartQuotient`). Its determinant is the *determinant line*
(`TauCeti.AffineGrassmannian.latticeChartDeterminant`), with the positive convention: it is the
determinant of the quotient of the standard lattice by `Λ`, not its dual.

For a morphism `f` over `Spec R` from `Y` to the chart, the sections of `f^* Q_N` over an affine
open `U` of `Y` are `X ^ (-N) Γ(Y, U)⟦X⟧ⁿ / Λ_U`, where `Λ_U` is the lattice of `U`
(`TauCeti.AffineGrassmannian.sectionsPullbackLatticeChartQuotientEquiv`). This description is
compatible with base change along morphisms `Y' ⟶ Y`: the pullback of the class of a Laurent vector
is the class of its coefficientwise image
(`TauCeti.AffineGrassmannian.pullbackSectionsLE_sectionsPullbackLatticeChartQuotientEquiv_symm_mk`).

The determinant line is ample
(`TauCeti.AffineGrassmannian.isAmple_latticeChartDeterminant`), by the ampleness of the Plücker line
bundles of the Grassmannians of the coefficient window. Raising the pole order from `N` to `N + 1`
enlarges the quotient by the free module `X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ`. For the closed
transition `T` of the charts and a morphism `f` over `Spec R` from `Y` to the chart of pole order
`N`, this gives a short exact sequence `0 ⟶ f^* Q_N ⟶ (f ≫ T)^* Q_{N+1} ⟶ 𝒪_Y^n ⟶ 0`, whose maps
are the inclusion and the lowest coefficient on sections over affine opens
(`TauCeti.AffineGrassmannian.exists_shortExact_latticeChartQuotient`). As the determinant of a free
sheaf is trivial, the determinant lines are compatible with the transitions, so that their classes
form a compatible system of ample classes on the diagram of charts
(`TauCeti.AffineGrassmannian.pullback_latticeChartDiagram_map_mk_latticeChartDeterminant`).

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, for
  the lattice charts and the determinant line bundle.
* G. Pappas, M. Rapoport, *Twisted loop groups and their affine flag varieties*, for line bundles on
  affine Grassmannians.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct Module.Grassmannian
open TauCeti.AlgebraicGeometry TauCeti.HahnModule
open TauCeti.LaurentSeries (mapRingHom_mem_lattice mem_piLattice_iff piLattice piLattice_antitone
  piLatticeQuotientEquiv piLatticeQuotientEquiv_mk piLatticeQuotientTensorEquiv
  piLatticeQuotientTensorEquiv_inclusion_symm_mk piLatticeQuotientTensorEquiv_projection_symm_mk
  piScalarRight_baseChange_latticeQuotientInclusionCokerSingleEquiv
  rTensor_piLatticeQuotientTensorEquiv_symm_mk)
open scoped LaurentSeries PowerSeries

namespace TauCeti.AffineGrassmannian

section LinearAlgebra

variable {R W W₁ W' C : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W₁]
  [Module R W₁] [AddCommGroup W'] [Module R W'] [AddCommGroup C] [Module R C]
  {p : W₁ →ₗ[R] W} {s : W →ₗ[R] W₁} {i : W₁ →ₗ[R] W'} {j : W' →ₗ[R] W₁} {q : W' →ₗ[R] C}
  (A : Type*) [CommRing A] [Algebra R A] (K : Submodule A (A ⊗[R] W))

/-- If `s` is a section of `p` and `i` is a split injection, then `K` is recovered from
`i (p⁻¹ K)` as its inverse image along `i ∘ s`. -/
private theorem comap_map_comap_baseChange (hp : p ∘ₗ s = .id) (hi : j ∘ₗ i = .id) :
    ((K.comap (p.baseChange A)).map (i.baseChange A)).comap ((i ∘ₗ s).baseChange A) = K := by
  rw [LinearMap.baseChange_comp, Submodule.comap_comp,
    Submodule.comap_map_eq_of_injective (LinearMap.baseChange_leftInverse hi).injective,
    ← Submodule.comap_comp, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id,
    Submodule.comap_id]

/-- If `s` is a section of `p`, then `i ∘ s ∘ p` and `i` agree modulo `i (p⁻¹ K)`. -/
private theorem baseChange_sub_mem_map_comap (hp : p ∘ₗ s = .id) (x : A ⊗[R] W₁) :
    i.baseChange A x - (i ∘ₗ s).baseChange A (p.baseChange A x) ∈
      (K.comap (p.baseChange A)).map (i.baseChange A) := by
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply, ← map_sub]
  refine Submodule.mem_map_of_mem ?_
  rw [Submodule.mem_comap, map_sub, LinearMap.baseChange_leftInverse hp, sub_self]
  exact zero_mem K

/-- If `s` is a section of `p` and `W₁ → W' → C → 0` is exact, then the kernel of `W' → C` is
`i (p⁻¹ K)` plus the image of `i ∘ s`. -/
private theorem ker_baseChange_eq_map_comap_sup_range (hp : p ∘ₗ s = .id)
    (hq : Function.Surjective q) (hiq : LinearMap.ker q = LinearMap.range i) :
    LinearMap.ker (q.baseChange A) = (K.comap (p.baseChange A)).map (i.baseChange A) ⊔
      LinearMap.range ((i ∘ₗ s).baseChange A) := by
  have hker : LinearMap.ker (q.baseChange A) = LinearMap.range (i.baseChange A) :=
    SetLike.ext (lTensor_exact A (LinearMap.exact_iff.mpr hiq) hq)
  refine hker.trans (le_antisymm ?_ (sup_le LinearMap.map_le_range ?_))
  · rintro _ ⟨x, rfl⟩
    rw [← sub_add_cancel (i.baseChange A x) ((i ∘ₗ s).baseChange A (p.baseChange A x))]
    exact Submodule.add_mem_sup (baseChange_sub_mem_map_comap A K hp x) ⟨_, rfl⟩
  · rw [LinearMap.baseChange_comp]
    exact LinearMap.range_comp_le_range _ _

end LinearAlgebra

variable (R : Type u) [CommRing R] (n N : ℕ)

/-- Linear algebra behind the comparison of the windows of pole orders `N` and `N + 1`. There are
linear maps `φ` between the windows, namely the coefficientwise lift, and `q` from the larger window
to `R^n`, namely the coefficient of `X ^ (-N - 1)`, such that for every submodule `K` of the scalar
extension of the smaller window, with `K'` the inverse image of `K` under the upper projection
followed by the image under the lower inclusion, `K` is the inverse image of `K'` along `φ`, the
kernel of `q` is `K' + im φ`, and `φ` sends the class of `v ∈ X ^ (-N) A⟦X⟧ⁿ` to the class of `v`
modulo `K'`. -/
private theorem exists_windowMaps :
    ∃ (φ : latticeQuotient R (Fin n → R) (-(N : ℤ)) N →ₗ[R]
        latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))
      (q : latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) →ₗ[R] (Fin n → R)),
      Function.Surjective q ∧ ∀ (A : Type u) [CommRing A] [Algebra R A],
        (∀ v : piLattice A (Fin n) (-((N + 1 : ℕ) : ℤ)),
          q.baseChange A ((piLatticeQuotientTensorEquiv R A (Fin n) (-((N + 1 : ℕ) : ℤ))
              ((N + 1 : ℕ) : ℤ)).symm (Submodule.Quotient.mk v)) =
            (TensorProduct.piScalarRight R A A (Fin n)).symm
              fun i ↦ (v.val i).coeff (-((N + 1 : ℕ) : ℤ))) ∧
        ∀ K : Submodule A (A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N),
        letI K' := (K.comap ((latticeQuotientProjection R (Fin n → R) (-(N : ℤ))
            (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))).baseChange A)).map
          ((latticeQuotientInclusion R (Fin n → R)
            (by omega : -((N + 1 : ℕ) : ℤ) ≤ -N) ((N + 1 : ℕ) : ℤ)).baseChange A)
        K = K'.comap (φ.baseChange A) ∧
          LinearMap.ker (q.baseChange A) = K' ⊔ LinearMap.range (φ.baseChange A) ∧
          ∀ v : piLattice A (Fin n) (-(N : ℤ)),
            (piLatticeQuotientTensorEquiv R A (Fin n) (-((N + 1 : ℕ) : ℤ))
                ((N + 1 : ℕ) : ℤ)).symm (Submodule.Quotient.mk
                  ⟨v, piLattice_antitone (by omega) v.property⟩) -
              φ.baseChange A ((piLatticeQuotientTensorEquiv R A (Fin n) (-(N : ℤ)) N).symm
                (Submodule.Quotient.mk v)) ∈ K' := by
  have hab : -((N + 1 : ℕ) : ℤ) ≤ -(N : ℤ) := by omega
  have hbc : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by omega
  let V := Fin n → R
  let p := latticeQuotientProjection R V (-(N : ℤ)) hbc
  let i := latticeQuotientInclusion R V hab ((N + 1 : ℕ) : ℤ)
  -- the coefficient section of `p` (the bounds `↑(N + 1)` and `↑N + 1` agree by definition) and a
  -- retraction of `i`
  let s : latticeQuotient R V (-(N : ℤ)) N →ₗ[R]
    latticeQuotient R V (-(N : ℤ)) ((N + 1 : ℕ) : ℤ) := windowTransitionSection R n N
  let j := LinearMap.snd R _ _ ∘ₗ
    (latticeQuotientSplit R V hab (by omega : -(N : ℤ) ≤ (N + 1 : ℕ))).toLinearMap
  let e := latticeQuotientInclusionCokerSingleEquiv R V
    (by omega : -((N + 1 : ℕ) : ℤ) + 1 = -N) (by omega : -(N : ℤ) ≤ (N + 1 : ℕ))
  have hp : p ∘ₗ s = .id := windowTransitionProjection_comp_section R n N
  have hi : j ∘ₗ i = .id := LinearMap.ext fun x ↦ by simp [i, j]
  have hq : Function.Surjective (e.toLinearMap ∘ₗ (LinearMap.range i).mkQ) :=
    e.surjective.comp (Submodule.mkQ_surjective _)
  refine ⟨i ∘ₗ s, e.toLinearMap ∘ₗ (LinearMap.range i).mkQ, hq, fun A _ _ ↦ ⟨fun v ↦ ?_, fun K ↦
    ⟨(comap_map_comap_baseChange A K hp hi).symm,
      ker_baseChange_eq_map_comap_sup_range A K hp hq
        (by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]), fun v ↦ ?_⟩⟩⟩
  · rw [LinearEquiv.eq_symm_apply]
    funext k
    rw [piScalarRight_baseChange_latticeQuotientInclusionCokerSingleEquiv,
      LinearEquiv.apply_symm_apply, piLatticeQuotientEquiv_mk]
  · -- compare both sides with the class of `v` in the window `[-N,N+1)`
    have h := baseChange_sub_mem_map_comap (i := i) A K hp
      ((piLatticeQuotientTensorEquiv R A (Fin n) (-(N : ℤ)) ((N + 1 : ℕ) : ℤ)).symm
        (Submodule.Quotient.mk v))
    rwa [(LinearEquiv.eq_symm_apply _).2 (piLatticeQuotientTensorEquiv_inclusion_symm_mk hab v),
      (LinearEquiv.eq_symm_apply _).2 (piLatticeQuotientTensorEquiv_projection_symm_mk hbc v)] at h

/-- The **universal quotient on the chart of pole order `N`**: the finite locally free sheaf whose
restriction to the point of a lattice `Λ` is `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def latticeChartQuotient : FiniteLocallyFreeSheaf (latticeChart R n N) :=
  stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N))

/-- The projection onto the universal quotient from the pullback of the sheaf of the coefficient
window `X ^ (-N) R⟦X⟧ⁿ / X ^ N R⟦X⟧ⁿ`. -/
def latticeChartQuotientπ :
    (Scheme.Modules.pullback (latticeChartToSpec R n N)).obj
        (tilde (ModuleCat.of R (latticeQuotient R (Fin n → R) (-(N : ℤ)) N))) ⟶
      (latticeChartQuotient R n N).obj :=
  stableClassifiedQuotientπ _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N))

instance : Epi (latticeChartQuotientπ R n N) :=
  inferInstanceAs (Epi (stableClassifiedQuotientπ _ _ (𝟙 _)
    (Category.id_comp (latticeChartToSpec R n N))))

/-- **The rank of the universal quotient** at a point of the chart is the rank of the Grassmannian
whose summand contains the point. -/
@[simp]
theorem rank_latticeChartQuotient (x : latticeChart R n N) :
    (latticeChartQuotient R n N).rank x =
      sigmaIndex (fun r : Fin (2 * N * n + 1) ↦ (schemeStableLocus (r : ℕ)
        (latticeQuotientShift R (Fin n → R) (-(N : ℤ)) N)).subscheme) x :=
  rank_stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N)) x

section Pullback

variable {R n N} {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N)
  (hf : f ≫ latticeChartToSpec R n N = π)

/-- The pullback of the universal quotient along a morphism `f` over `Spec R` is the quotient
classified by `f`. -/
def pullbackLatticeChartQuotientIso :
    (FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N) ≅
      stableClassifiedQuotient _ _ f hf :=
  pullbackStableClassifiedQuotientIso _ _ _ _ f hf hf (Category.comp_id f)

/-- The identification of the pullback of the universal quotient with the quotient classified by `f`
is compatible with the projections. -/
@[reassoc]
theorem map_latticeChartQuotientπ_pullbackLatticeChartQuotientIso_hom :
    (Scheme.Modules.pullback f).map (latticeChartQuotientπ R n N) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≫
          (pullbackLatticeChartQuotientIso f hf).hom.hom =
      (Scheme.Modules.pullbackCompIsoOfEq hf).hom.app _ ≫ stableClassifiedQuotientπ _ _ f hf :=
  map_stableClassifiedQuotientπ_pullbackStableClassifiedQuotientIso_hom _ _ _ _ f hf hf
    (Category.comp_id f)

/-- The identifications of the pullbacks of the universal quotient along `f` and along `f' = g ≫ f`
correspond under base change along `g`. -/
@[reassoc]
theorem map_pullbackLatticeChartQuotientIso_hom_comp {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)}
    (g : Y' ⟶ Y) {f' : Y' ⟶ latticeChart R n N} (hf' : f' ≫ latticeChartToSpec R n N = π')
    (hπ : g ≫ π = π') (h : g ≫ f = f') :
    (FiniteLocallyFreeSheaf.pullback g).map (pullbackLatticeChartQuotientIso f hf).hom ≫
        (pullbackStableClassifiedQuotientIso _ _ f hf g hπ hf' h).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq h).hom.app (latticeChartQuotient R n N) ≫
        (pullbackLatticeChartQuotientIso f' hf').hom :=
  map_pullbackStableClassifiedQuotientIso_hom_comp _ _ (𝟙 _) (Category.id_comp _) f hf hf
    (Category.comp_id f) g hπ hf' h h

/-- **The universal quotient in terms of lattices.** Let `f` be a morphism over `Spec R` from `Y` to
the chart of pole order `N`, let `U` be an affine open of `Y` with coordinate ring `A`, and let
`Λ ⊆ A⸨X⸩ⁿ` be the lattice of the point `Spec A ≅ U ⟶ latticeChart R n N`. The sections over `U` of
the pullback of the universal quotient along `f` are `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def sectionsPullbackLatticeChartQuotientEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
      by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
    Γ(((FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N)).obj, U) ≃ₗ[Γ(Y, U)]
      piLattice Γ(Y, U) (Fin n) (-(N : ℤ)) ⧸
        Λ.val.toSubmodule.comap (piLattice Γ(Y, U) (Fin n) (-(N : ℤ))).subtype :=
  letI := π.sectionsAlgebra U
  let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
    by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
  Scheme.Modules.sectionsLinearEquiv
      ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)) U ≪≫ₗ
    sectionsStableClassifiedQuotientEquiv _ _ f hf hU ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (stableCoproductKernel_eq_latticeChartEquiv_symm _ _ _) ≪≫ₗ
    ProjectiveLattice.quotientBoundedTensorEquiv R Γ(Y, U) Λ

/-- The section of the pullback of the universal quotient corresponding to the class of
`v ∈ X ^ (-N) A⟦X⟧ⁿ` is the image of the class of `v` in the scalar-extended coefficient window. -/
theorem sectionsPullbackLatticeChartQuotientEquiv_symm_mk {U : Y.Opens} (hU : IsAffineOpen U)
    (v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ))) :
    letI := π.sectionsAlgebra U
    (sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm (Submodule.Quotient.mk v) =
      (pullbackLatticeChartQuotientIso f hf).inv.hom.app U
        ((stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU
          ((piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
            (Submodule.Quotient.mk v)))) := by
  let := π.sectionsAlgebra U
  let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
    by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
  let x := (piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
    (Submodule.Quotient.mk v)
  let s := (stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU x)
  -- the four factors of `sectionsPullbackLatticeChartQuotientEquiv`
  let i := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let e₁ := Scheme.Modules.sectionsLinearEquiv i U
  let e₂ := sectionsStableClassifiedQuotientEquiv _ _ f hf hU
  let e₃ := Submodule.quotEquivOfEq _ _ (stableCoproductKernel_eq_latticeChartEquiv_symm _
    (hU.fromSpec ≫ f) (by rw [Category.assoc, hf, π.fromSpec_toSpec hU]))
  let e₄ := ProjectiveLattice.quotientBoundedTensorEquiv R Γ(Y, U) Λ
  refine (LinearEquiv.symm_apply_eq _).2 (Eq.symm ?_)
  calc
    _ = e₄ (e₃ (e₂ (e₁ (i.inv.app U s)))) := rfl
    _ = e₄ (e₃ (e₂ s)) := by
      rw [← Scheme.Modules.sectionsLinearEquiv_symm_apply, e₁.apply_symm_apply]
    _ = e₄ (e₃ (Submodule.Quotient.mk x)) :=
      congrArg (fun y ↦ e₄ (e₃ y)) (sectionsStableClassifiedQuotientEquiv_π_app _ _ f hf hU x)
    _ = e₄ (Submodule.Quotient.mk x) := congrArg e₄ (Submodule.quotEquivOfEq_mk _ _ _ x)
    _ = Submodule.Quotient.mk v := ProjectiveLattice.quotientBoundedTensorEquiv_mk_symm_mk _ Λ v

/-- **Base change of the lattice description.** Let `g : Y' ⟶ Y` be a morphism, let `f' = g ≫ f`,
and let `V ≤ g⁻¹ U` be affine opens. Under `g^* f^* Q_N ≅ f'^* Q_N`, the pullback of the section
over `U` given by the class of `v ∈ X ^ (-N) Γ(Y, U)⟦X⟧ⁿ` is the section over `V` given by the class
of the coefficientwise image of `v`. -/
theorem pullbackSectionsLE_sectionsPullbackLatticeChartQuotientEquiv_symm_mk
    {Y' : Scheme.{u}} {π' : Y' ⟶ Spec (.of R)} (g : Y' ⟶ Y) {f' : Y' ⟶ latticeChart R n N}
    (hf' : f' ≫ latticeChartToSpec R n N = π') (h : g ≫ f = f') {U : Y.Opens}
    (hU : IsAffineOpen U) {V : Y'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U)
    (v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ))) :
    ((FiniteLocallyFreeSheaf.pullbackCompIsoOfEq h).hom.app (latticeChartQuotient R n N)).hom.app V
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _).symm).app V
          (g.pullbackSectionsLE _ U V hVU
            ((sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm (Submodule.Quotient.mk v)))) =
      (sectionsPullbackLatticeChartQuotientEquiv f' hf' hV).symm (Submodule.Quotient.mk
        ⟨fun i ↦ HahnSeries.mapRingHom (g.appLE U V hVU).hom (v.val i),
          mem_piLattice_iff.mpr fun i ↦
            mapRingHom_mem_lattice _ (mem_piLattice_iff.mp v.property i)⟩) := by
  have hπ : g ≫ π = π' := by rw [← hf, ← hf', ← h, Category.assoc]
  let := π.sectionsAlgebra U
  let := π'.sectionsAlgebra V
  let i := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let i' := (Scheme.Modules.isFiniteLocallyFree Y').ι.mapIso
    (pullbackLatticeChartQuotientIso f' hf')
  let x := (piLatticeQuotientTensorEquiv R Γ(Y, U) (Fin n) (-(N : ℤ)) N).symm
    (Submodule.Quotient.mk v)
  let s := (stableClassifiedQuotientπ _ _ f hf).app U (π.pullbackTildeSectionsEquiv (.of R _) hU x)
  let s' := (pullbackLatticeChartQuotientIso f hf).inv.hom.app U s
  let z := (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _).symm).app V
    (g.pullbackSectionsLE _ U V hVU s')
  have key := congrArg (fun φ ↦ φ.hom.app V z)
    (map_pullbackLatticeChartQuotientIso_hom_comp f hf g hf' hπ h)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app_apply,
    FiniteLocallyFreeSheaf.pullback_map_hom] at key
  have hz : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g _)).app V z =
      g.pullbackSectionsLE _ U V hVU s' := by
    simp [z, ← Scheme.Modules.Hom.comp_app_apply]
  have hs : (pullbackLatticeChartQuotientIso f hf).hom.hom.app U s' = s :=
    i.modules_inv_hom_id_app_apply U s
  have hx : (Scheme.Hom.appLEₐ g hπ hVU).toLinearMap.rTensor _ x =
      (piLatticeQuotientTensorEquiv R Γ(Y', V) (Fin n) (-(N : ℤ)) N).symm (Submodule.Quotient.mk
        ⟨fun i ↦ HahnSeries.mapRingHom (g.appLE U V hVU).hom (v.val i),
          mem_piLattice_iff.mpr fun i ↦
            mapRingHom_mem_lattice _ (mem_piLattice_iff.mp v.property i)⟩) := by
    simp only [x, rTensor_piLatticeQuotientTensorEquiv_symm_mk, ← AlgHom.toRingHom_eq_coe,
      Scheme.Hom.appLEₐ_toRingHom]
  rw [hz, Scheme.Hom.pullbackSectionsLE_naturality, hs,
    pullbackStableClassifiedQuotientIso_hom_app_pullbackSectionsLE _ _ f hf g hπ hf' h hU hV hVU x,
    hx] at key
  rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk,
    sectionsPullbackLatticeChartQuotientEquiv_symm_mk]
  refine (Scheme.Modules.sectionsLinearEquiv i' V).injective ?_
  rw [Scheme.Modules.sectionsLinearEquiv_apply, Scheme.Modules.sectionsLinearEquiv_apply]
  exact key.symm.trans (i'.modules_inv_hom_id_app_apply V _).symm

end Pullback

/-- The **determinant line on the chart of pole order `N`**, the determinant of the universal
quotient. At the point of a lattice `Λ` over `A` it is `det (X ^ (-N) A⟦X⟧ⁿ / Λ)`. -/
abbrev latticeChartDeterminant : InvertibleSheaf (latticeChart R n N) :=
  (latticeChartQuotient R n N).det

/-- **The determinant line is ample** on the chart of every pole order, over an arbitrary
commutative ring. -/
theorem isAmple_latticeChartDeterminant :
    (LineBundleClass.mk (latticeChartDeterminant R n N)).IsAmple :=
  isAmple_det_stableClassifiedQuotient _ _ _ _

/-- **The universal quotients of consecutive charts.** Let `T` be the transition from the chart of
pole order `N` to the chart of pole order `N + 1`, and let `f` be a morphism over `Spec R` from
`π : Y ⟶ Spec R` to the chart of pole order `N`. The pullbacks of the universal quotients of the two
charts fit in a short exact sequence `0 ⟶ f^* Q_N ⟶ (f ≫ T)^* Q_{N+1} ⟶ π^* (R^n)~ ⟶ 0`, and
`π^* (R^n)~` is free of rank `n`. Over an affine open with coordinate ring `A` and lattice `Λ` it is
the sequence
`0 ⟶ X ^ (-N) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ ⟶ 0`:
the first map is induced by the inclusion, and the second one takes the coefficient of
`X ^ (-N - 1)`. -/
theorem exists_shortExact_latticeChartQuotient {R : Type u} [CommRing R] {n N : ℕ} {Y : Scheme.{u}}
    {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N) (hf : f ≫ latticeChartToSpec R n N = π) :
    have hf' : (f ≫ latticeChartTransition R n N) ≫ latticeChartToSpec R n (N + 1) = π := by
      rw [Category.assoc, latticeChartTransition_toSpec, hf]
    ∃ (a : ((FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N)).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback (f ≫ latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj)
      (b : ((FiniteLocallyFreeSheaf.pullback (f ≫ latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj ⟶
        (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R (Fin n → R))))
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact ∧
        ∀ (U : Y.Opens) (hU : IsAffineOpen U),
          letI := π.sectionsAlgebra U
          (∀ v : piLattice Γ(Y, U) (Fin n) (-(N : ℤ)),
            a.app U ((sectionsPullbackLatticeChartQuotientEquiv f hf hU).symm
                (Submodule.Quotient.mk v)) =
              (sectionsPullbackLatticeChartQuotientEquiv _ hf' hU).symm
                (Submodule.Quotient.mk ⟨v, piLattice_antitone (by omega) v.property⟩)) ∧
          ∀ v : piLattice Γ(Y, U) (Fin n) (-((N + 1 : ℕ) : ℤ)),
            b.app U ((sectionsPullbackLatticeChartQuotientEquiv _ hf' hU).symm
                (Submodule.Quotient.mk v)) =
              π.pullbackTildeSectionsEquiv (.of R (Fin n → R)) hU
                ((TensorProduct.piScalarRight R Γ(Y, U) Γ(Y, U) (Fin n)).symm
                  fun i ↦ (v.val i).coeff (-((N + 1 : ℕ) : ℤ))) := by
  intro hf'
  obtain ⟨φ, q, hq, h⟩ := exists_windowMaps R n N
  have hK (U : Y.Opens) (hU : IsAffineOpen U) :=
    letI := π.sectionsAlgebra U
    stableCoproductKernel_comp_latticeChartTransition (hU.fromSpec ≫ f)
      (by rw [Category.assoc, hf, π.fromSpec_toSpec hU])
  simp only [Category.assoc] at hK
  obtain ⟨a, b, hz, hex, ha, hb⟩ := exists_shortExact_stableClassifiedQuotient _ _ _ _ f hf
    (f ≫ latticeChartTransition R n N) hf' φ q hq
    (fun U hU ↦ letI := π.sectionsAlgebra U; ((h _).2 _).1.trans (by rw [hK U hU]))
    (fun U hU ↦ letI := π.sectionsAlgebra U; ((h _).2 _).2.1.trans (by rw [hK U hU]))
  let e₁ := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)
  let e₂ := (Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    (pullbackLatticeChartQuotientIso (f ≫ latticeChartTransition R n N) hf')
  have hz' : (e₁.hom ≫ a ≫ e₂.inv) ≫ e₂.hom ≫ b = 0 := by
    rw [Category.assoc, Category.assoc, e₂.inv_hom_id_assoc, hz, comp_zero]
  refine ⟨e₁.hom ≫ a ≫ e₂.inv, e₂.hom ≫ b, hz',
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk a b hz)
      (S₂ := .mk (e₁.hom ≫ a ≫ e₂.inv) (e₂.hom ≫ b) hz') e₁.symm e₂.symm (Iso.refl _)
      (e₁.inv_hom_id_assoc _) ((e₂.inv_hom_id_assoc _).trans (Category.comp_id _).symm)) hex,
    fun U hU ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · let := π.sectionsAlgebra U
    have he (s) : e₁.hom.app U (e₁.inv.app U s) = s := e₁.modules_inv_hom_id_app_apply U s
    have ha' (s) := congrArg (fun ρ ↦ Scheme.Modules.Hom.app ρ U s) ha
    simp only [Scheme.Modules.Hom.comp_app_apply] at ha'
    rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk,
      sectionsPullbackLatticeChartQuotientEquiv_symm_mk, Scheme.Modules.Hom.comp_app_apply,
      Scheme.Modules.Hom.comp_app_apply]
    refine congrArg (e₂.inv.app U) (((congrArg (a.app U) (he _)).trans (ha' _)).trans ?_)
    rw [π.pullbackTildeSectionsEquiv_naturality]
    refine (sectionsStableClassifiedQuotientEquiv _ _ _ hf' hU).injective ?_
    rw [sectionsStableClassifiedQuotientEquiv_π_app, sectionsStableClassifiedQuotientEquiv_π_app,
      eq_comm, Submodule.Quotient.eq, hK U hU]
    exact ((h _).2 _).2.2 v
  · let := π.sectionsAlgebra U
    have he (s) : e₂.hom.app U (e₂.inv.app U s) = s := e₂.modules_inv_hom_id_app_apply U s
    have hb' (s) := congrArg (fun ρ ↦ Scheme.Modules.Hom.app ρ U s) hb
    simp only [Scheme.Modules.Hom.comp_app_apply] at hb'
    rw [sectionsPullbackLatticeChartQuotientEquiv_symm_mk, Scheme.Modules.Hom.comp_app_apply]
    refine ((congrArg (b.app U) (he _)).trans (hb' _)).trans ?_
    rw [π.pullbackTildeSectionsEquiv_naturality]
    exact congrArg _ ((h _).1 v)

/-- **The determinant line is compatible with raising the pole order.** The determinant line on the
chart of pole order `N + 1` restricts to the determinant line on the chart of pole order `N`. -/
theorem pullback_latticeChartTransition_mk_latticeChartDeterminant :
    LineBundleClass.pullback (latticeChartTransition R n N)
        (.mk (latticeChartDeterminant R n (N + 1))) = .mk (latticeChartDeterminant R n N) := by
  let π := latticeChartToSpec R n N
  obtain ⟨a, b, h, hex, -⟩ := exists_shortExact_latticeChartQuotient (𝟙 _) (Category.id_comp π)
  -- the third term is the free sheaf of rank `n`, whose determinant is trivial
  let e : (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R (Fin n → R))) ≅
      (FiniteLocallyFreeSheaf.free (latticeChart R n N) (ULift.{u} (Fin n))).obj :=
    (Scheme.Modules.pullback π).mapIso (FiniteLocallyFreeSheaf.tildePiIsoFree (.of R) n) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackFreeIso π (ULift.{u} (Fin n)))
  have hz : a ≫ b ≫ e.hom = 0 := by rw [reassoc_of% h, zero_comp]
  have key := LineBundleClass.mk_det_of_shortExact (f := a) (g := b ≫ e.hom) (hz := hz) <|
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk (S₁ := .mk a b h)
      (S₂ := .mk a (b ≫ e.hom) hz) (Iso.refl _) (Iso.refl _) e) hex
  rwa [LineBundleClass.mk_det_free, mul_one, ← LineBundleClass.pullback_mk_det _ (Iso.refl _),
    ← LineBundleClass.pullback_mk_det _ (Iso.refl _), Category.id_comp,
    LineBundleClass.pullback_id] at key

/-- **The determinant lines on the diagram of charts.** For `N ≤ M`, the determinant line on the
chart of pole order `M` restricts to the determinant line on the chart of pole order `N`. -/
theorem pullback_latticeChartDiagram_map_mk_latticeChartDeterminant {N M : ℕ} (h : N ≤ M) :
    LineBundleClass.pullback ((latticeChartDiagram R n).map (homOfLE h)).left
        (.mk (latticeChartDeterminant R n M)) = .mk (latticeChartDeterminant R n N) := by
  induction M, h using Nat.le_induction with
  | base =>
    exact (congrArg (fun φ ↦ LineBundleClass.pullback φ.left _)
      ((latticeChartDiagram R n).map_id N)).trans (LineBundleClass.pullback_id _)
  | succ M h ih =>
    rw [← homOfLE_comp h M.le_succ, Functor.map_comp, Over.comp_left,
      ← LineBundleClass.pullback_comp, latticeChartDiagram_map_homOfLE_succ_left,
      pullback_latticeChartTransition_mk_latticeChartDeterminant, ih]

end TauCeti.AffineGrassmannian
