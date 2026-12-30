/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.ChartDiagram
public import TauCeti.AlgebraicGeometry.Grassmannian.StableLocus.Quotient
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule.ShortExact
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Biproduct

/-!
# The determinant line on the lattice charts of the loop Grassmannian of `GL_n`

Let `R` be a commutative ring. The chart of pole order `N` of the loop Grassmannian of `GL_n`
(`TauCeti.AffineGrassmannian.latticeChart R n N`) represents the lattices `Λ ⊆ A⸨X⸩ⁿ` with
`X ^ N A⟦X⟧ⁿ ⊆ Λ ⊆ X ^ (-N) A⟦X⟧ⁿ`. The quotients `X ^ (-N) A⟦X⟧ⁿ / Λ` are finite projective over
`A` and glue to a finite locally free sheaf `Q_N` on the chart, the universal quotient
(`TauCeti.AffineGrassmannian.latticeChartQuotient`). Its determinant is the *determinant line*
(`TauCeti.AffineGrassmannian.latticeChartDeterminant`), with the positive convention: it is the
determinant of the quotient of the standard lattice by `Λ`, not its dual.

The determinant line is ample
(`TauCeti.AffineGrassmannian.isAmple_latticeChartDeterminant`), by the ampleness of the Plücker line
bundles of the Grassmannians of the coefficient window. Raising the pole order from `N` to `N + 1`
enlarges the quotient by the free module `X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ`, which gives a short
exact sequence `0 ⟶ Q_N ⟶ T^* Q_{N+1} ⟶ 𝒪^n ⟶ 0` for the closed transition `T` of the charts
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
  have hi' : Function.Injective (i.baseChange A) :=
    Function.LeftInverse.injective (g := j.baseChange A) fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hi, LinearMap.baseChange_id,
        LinearMap.id_apply]
  rw [LinearMap.baseChange_comp, Submodule.comap_comp, Submodule.comap_map_eq_of_injective hi',
    ← Submodule.comap_comp, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id,
    Submodule.comap_id]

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
    set y := s.baseChange A (p.baseChange A x)
    have hy : p.baseChange A y = p.baseChange A x := by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id,
        LinearMap.id_apply]
    rw [← sub_add_cancel x y, map_add]
    refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ?_)
      ⟨p.baseChange A x, by rw [LinearMap.baseChange_comp, LinearMap.comp_apply]⟩
    rw [Submodule.mem_comap, map_sub, hy, sub_self]
    exact zero_mem K
  · rw [LinearMap.baseChange_comp]
    exact LinearMap.range_comp_le_range _ _

end LinearAlgebra

/-- A short exact sequence transported to objects isomorphic to its terms. -/
private theorem exists_shortExact_of_iso {C : Type*} [Category C] [Preadditive C]
    {S : ShortComplex C} (hS : S.ShortExact) {X₁ X₂ X₃ : C} (e₁ : X₁ ≅ S.X₁) (e₂ : X₂ ≅ S.X₂)
    (e₃ : X₃ ≅ S.X₃) :
    ∃ (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact :=
  ⟨e₁.hom ≫ S.f ≫ e₂.inv, e₂.hom ≫ S.g ≫ e₃.inv, by simp,
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁.symm e₂.symm e₃.symm) hS⟩

variable (R : Type u) [CommRing R] (n N : ℕ)

/-- Linear algebra behind the comparison of the windows of pole orders `N` and `N + 1`. There are
linear maps `φ` between the windows, namely the coefficientwise lift, and `q` from the larger window
to `R^n`, namely the coefficient of `X ^ (-N - 1)`, such that for every submodule `K` of the scalar
extension of the smaller window, with `K'` the inverse image of `K` under the upper projection
followed by the image under the lower inclusion, `K` is the inverse image of `K'` along `φ` and the
kernel of `q` is `K' + im φ`. -/
private theorem exists_windowMaps :
    ∃ (φ : latticeQuotient R (Fin n → R) (-(N : ℤ)) N →ₗ[R]
        latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))
      (q : latticeQuotient R (Fin n → R) (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) →ₗ[R] (Fin n → R)),
      Function.Surjective q ∧ ∀ (A : Type u) [CommRing A] [Algebra R A]
        (K : Submodule A (A ⊗[R] latticeQuotient R (Fin n → R) (-(N : ℤ)) N)),
        letI K' := (K.comap ((latticeQuotientProjection R (Fin n → R) (-(N : ℤ))
            (by omega : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ))).baseChange A)).map
          ((latticeQuotientInclusion R (Fin n → R)
            (by omega : -((N + 1 : ℕ) : ℤ) ≤ -N) ((N + 1 : ℕ) : ℤ)).baseChange A)
        K = K'.comap (φ.baseChange A) ∧
          LinearMap.ker (q.baseChange A) = K' ⊔ LinearMap.range (φ.baseChange A) := by
  have hab : -((N + 1 : ℕ) : ℤ) ≤ -(N : ℤ) := by omega
  have hbc : (N : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by omega
  let V := Fin n → R
  let p := latticeQuotientProjection R V (-(N : ℤ)) hbc
  let i := latticeQuotientInclusion R V hab ((N + 1 : ℕ) : ℤ)
  -- the coefficient section of `p` and a retraction of `i`
  let s := (latticeQuotientSplit R V (by omega : -(N : ℤ) ≤ N) hbc).symm.toLinearMap ∘ₗ
    LinearMap.inl R _ _
  let j := LinearMap.snd R _ _ ∘ₗ
    (latticeQuotientSplit R V hab (by omega : -(N : ℤ) ≤ (N + 1 : ℕ))).toLinearMap
  let e := latticeQuotientInclusionCokerSingleEquiv R V
    (by omega : -((N + 1 : ℕ) : ℤ) + 1 = -N) (by omega : -(N : ℤ) ≤ (N + 1 : ℕ))
  have hp : p ∘ₗ s = .id := LinearMap.ext fun x ↦ by
    simp [p, s, ← latticeQuotientSplit_fst R V (by omega : -(N : ℤ) ≤ N)]
  have hi : j ∘ₗ i = .id := LinearMap.ext fun x ↦ by simp [i, j]
  have hq : Function.Surjective (e.toLinearMap ∘ₗ (LinearMap.range i).mkQ) :=
    e.surjective.comp (Submodule.mkQ_surjective _)
  exact ⟨i ∘ₗ s, e.toLinearMap ∘ₗ (LinearMap.range i).mkQ, hq, fun A _ _ K ↦
    ⟨(comap_map_comap_baseChange A K hp hi).symm,
      ker_baseChange_eq_map_comap_sup_range A K hp hq
        (by rw [LinearEquiv.ker_comp, Submodule.ker_mkQ])⟩⟩

/-- The **universal quotient on the chart of pole order `N`**: the finite locally free sheaf whose
restriction to the point of a lattice `Λ` is `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def latticeChartQuotient : FiniteLocallyFreeSheaf (latticeChart R n N) :=
  stableClassifiedQuotient _ _ (𝟙 _) (Category.id_comp (latticeChartToSpec R n N))

section Pullback

variable {R n N} {Y : Scheme.{u}} {π : Y ⟶ Spec (.of R)} (f : Y ⟶ latticeChart R n N)
  (hf : f ≫ latticeChartToSpec R n N = π)

/-- The pullback of the universal quotient along a morphism `f` over `Spec R` is the quotient
classified by `f`. -/
def pullbackLatticeChartQuotientIso :
    (FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N) ≅
      stableClassifiedQuotient _ _ f hf :=
  pullbackStableClassifiedQuotientIso _ _ _ _ f hf hf (Category.comp_id f)

/-- **The universal quotient in terms of lattices.** Let `f` be a morphism over `Spec R` from `Y` to
the chart of pole order `N`, let `U` be an affine open of `Y` with coordinate ring `A`, and let
`Λ ⊆ A⸨X⸩ⁿ` be the lattice of the point `Spec A ≅ U ⟶ latticeChart R n N`. The sections over `U` of
the pullback of the universal quotient along `f` are `X ^ (-N) A⟦X⟧ⁿ / Λ`. -/
def sectionsPullbackLatticeChartQuotientEquiv {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := π.sectionsAlgebra U
    let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
      by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
    Γ(((FiniteLocallyFreeSheaf.pullback f).obj (latticeChartQuotient R n N)).obj, U) ≃ₗ[Γ(Y, U)]
      LaurentSeries.piLattice Γ(Y, U) (Fin n) (-(N : ℤ)) ⧸
        Λ.val.toSubmodule.comap (LaurentSeries.piLattice Γ(Y, U) (Fin n) (-(N : ℤ))).subtype :=
  letI := π.sectionsAlgebra U
  let Λ := (latticeChartEquiv R n N Γ(Y, U)).symm ⟨hU.fromSpec ≫ f,
    by rw [Category.assoc, hf, π.fromSpec_toSpec hU]⟩
  Scheme.Modules.sectionsLinearEquiv
      ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso (pullbackLatticeChartQuotientIso f hf)) U ≪≫ₗ
    sectionsStableClassifiedQuotientEquiv _ _ f hf hU ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (by
      simp only [Λ, ← stableCoproductKernel_latticeChartEquiv, Equiv.apply_symm_apply]) ≪≫ₗ
    ProjectiveLattice.quotientBoundedTensorEquiv R Γ(Y, U) Λ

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
pole order `N` to the chart of pole order `N + 1`. The universal quotients `Q` of the two charts fit
in a short exact sequence `0 ⟶ Q_N ⟶ T^* Q_{N+1} ⟶ 𝒪^n ⟶ 0`. This is the version in families of the
sequence `0 ⟶ X ^ (-N) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / Λ ⟶ X ^ (-N - 1) A⟦X⟧ⁿ / X ^ (-N) A⟦X⟧ⁿ ⟶ 0`
for a lattice `Λ` of pole order at most `N`. -/
theorem exists_shortExact_latticeChartQuotient :
    ∃ (a : (latticeChartQuotient R n N).obj ⟶
        ((FiniteLocallyFreeSheaf.pullback (latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj)
      (b : ((FiniteLocallyFreeSheaf.pullback (latticeChartTransition R n N)).obj
          (latticeChartQuotient R n (N + 1))).obj ⟶
        (FiniteLocallyFreeSheaf.free (latticeChart R n N) (ULift.{u} (Fin n))).obj)
      (h : a ≫ b = 0), (ShortComplex.mk a b h).ShortExact := by
  let π := latticeChartToSpec R n N
  obtain ⟨φ, q, hq, h⟩ := exists_windowMaps R n N
  have hK (U : (latticeChart R n N).Opens) (hU : IsAffineOpen U) :=
    letI := π.sectionsAlgebra U
    stableCoproductKernel_comp_latticeChartTransition (hU.fromSpec ≫ 𝟙 _)
      (by rw [Category.assoc, Category.id_comp, π.fromSpec_toSpec hU])
  simp only [Category.assoc, Category.id_comp] at hK
  obtain ⟨_, _, _, hex⟩ := exists_shortExact_stableClassifiedQuotient _ _ _ _ (𝟙 _)
    (Category.id_comp π) (latticeChartTransition R n N) latticeChartTransition_toSpec φ q hq
    (fun U hU ↦ letI := π.sectionsAlgebra U; (h _ _).1.trans (by rw [hK U hU]))
    (fun U hU ↦ letI := π.sectionsAlgebra U; (h _ _).2.trans (by rw [hK U hU]))
  let e₂ := (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
    (pullbackLatticeChartQuotientIso (latticeChartTransition R n N) latticeChartTransition_toSpec)
  let e₃ : (Scheme.Modules.pullback π).obj (tilde (ModuleCat.of R (Fin n → R))) ≅
      (FiniteLocallyFreeSheaf.free (latticeChart R n N) (ULift.{u} (Fin n))).obj :=
    (Scheme.Modules.pullback π).mapIso (FiniteLocallyFreeSheaf.tildePiIsoFree (.of R) n) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackFreeIso π (ULift.{u} (Fin n)))
  exact exists_shortExact_of_iso hex (Iso.refl _) e₂ e₃.symm

/-- **The determinant line is compatible with raising the pole order.** The determinant line on the
chart of pole order `N + 1` restricts to the determinant line on the chart of pole order `N`. -/
theorem pullback_latticeChartTransition_mk_latticeChartDeterminant :
    LineBundleClass.pullback (latticeChartTransition R n N)
        (.mk (latticeChartDeterminant R n (N + 1))) = .mk (latticeChartDeterminant R n N) := by
  obtain ⟨a, b, h, hex⟩ := exists_shortExact_latticeChartQuotient R n N
  have key := LineBundleClass.mk_det_of_shortExact hex
  rw [LineBundleClass.mk_det_free, mul_one] at key
  rw [LineBundleClass.pullback_mk, ← key, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible _).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDetIso _ _)⟩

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
