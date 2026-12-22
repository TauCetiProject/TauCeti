/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ParallelogramLaw.AnalyticFamily
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Trivialization
public import TauCeti.Analysis.Complex.AppellHumbert.Doubling
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization
public import TauCeti.Topology.Algebra.PointTopology.Scheme.HomogeneousCoordinates

/-!
# Projective embeddings of a uniformised group scheme are given by theta functions

Let `k` be a commutative ring with an algebra structure on `ℂ`, for instance `ℂ`, `ℝ` or `ℚ`,
let `A` be a group scheme over `k` with a uniformisation `e : V → A(ℂ)` of its complex points
over `k` with kernel `L` (`TauCeti.SchemePointTopology.IsUniformization`), and let `N` be a
globally generated line bundle on `A` whose class satisfies the parallelogram law
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw`). This file proves that `N` has
theta coordinates along `e`: there are Appell–Humbert data `D` for `L` and theta functions `θ_t`
for `D`, one for each global section `t` of `N`, such that, for every `z`, the vector `θ z` is a
vector of homogeneous coordinates of the point `e z` for the family of all global sections. If
sections `s i` define a projective embedding, the Riemann form of `D` is positive. This is the
existence half of the Appell–Humbert theorem for the line bundle of a projective embedding,
without analytification: the hypothesis on the class of `N` replaces the theorem of the cube.

## The proof

Choose a vector `v g` of homogeneous coordinates of every complex point `g` of `A` for the family
of all global sections, and a section `i g` with `v g (i g) ≠ 0`. The functions
`Φ (g, h) = v h (i g)` are the coordinates read in the chart at `g`. Along an analytic family,
a quotient of homogeneous coordinates is analytic at every parameter where its denominator does
not vanish
(`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.analyticAt_div_of_isHomogeneousCoordinates`).
Since `v g (i g) ≠ 0`, the transition functions between the charts are analytic along `e` on the
chart at `g`.

The parallelogram law gives a function `C` without zeros on pairs of complex points such that
`C (g, h) * (v (g h) k * v (g / h) l * v 1 m ^ 2) / (v g i * v h j) ^ 2` is analytic along every
pair of analytic families, at every parameter where the denominator `v g i * v h j` does not
vanish
(`TauCeti.AlgebraicGeometry.LineBundleClass.ParallelogramLaw.exists_ne_zero_analyticAt_mul_div`).
With `i = i g` and `j = i h` the denominator does not vanish at `(g, h)`.

These are the hypotheses of `TauCeti.exists_appellHumbertData_of_analyticAt`, which solves the
doubling equation for a function `σ` without zeros and finds the datum `D` with
`σ (z + l) = D.factor l z * σ z`. The products `σ z * v (e z) i` are then theta coordinates
(`TauCeti.AlgebraicGeometry.hasThetaCoordinates_of_analyticAt_mul`). For a projective embedding,
two points with a common vector of homogeneous coordinates are equal
(`TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_of_isHomogeneousCoordinates_of_comp_eq`), so the
theta coordinates separate the points of `V / L` and the Riemann form is positive
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.isPositive`).

## Main results

* `TauCeti.AlgebraicGeometry.exists_hasThetaCoordinates_of_isUniformization`: a globally
  generated line bundle with the parallelogram law has theta coordinates along a uniformisation,
  for the family of all its global sections.
* `TauCeti.AlgebraicGeometry.exists_isPositive_hasThetaCoordinates_of_isUniformization`: for
  sections without common zero whose morphism to projective space over `k` is a monomorphism, as
  for a projective embedding, there are theta coordinates of a type with positive Riemann form.

## References

* D. Mumford, *Abelian varieties*, Sections 1–3.
* L. Breen, *Fonctions thêta et théorème du cube*, Lecture Notes in Mathematics 980 (1983).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open SchemePointTopology

variable {k : Type} [CommRing k] [Algebra k ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {N : InvertibleSheaf A.left} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)} {L : Submodule ℤ V}

/-- **Line bundles with the parallelogram law have theta coordinates along a uniformisation.**
Let `e : V → A(ℂ)` be a uniformisation of the complex points of a group scheme `A` over a ring
`k` with an algebra structure on `ℂ`, with kernel `L`, and let `N` be a globally generated line
bundle on `A` whose class satisfies the parallelogram law. Then there are Appell–Humbert data
`D` for `L` and functions `θ` such that `N` has theta coordinates `θ` of type `D` along `e` for
the family of all its global sections. By
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.comp_sections`, every family `s` of sections of
`N` then has the theta coordinates `θ z (s i)`, of the same type `D`. -/
theorem exists_hasThetaCoordinates_of_isUniformization (he : IsUniformization e)
    (hL : e.ker = L.toAddSubgroup) (hN : (LineBundleClass.mk N).ParallelogramLaw)
    (hgen : N.IsGloballyGenerated) :
    ∃ (D : AppellHumbertData L) (θ : V → Γ(N.obj, ⊤) → ℂ),
      HasThetaCoordinates N.obj id (fun z ↦ (e z).toMul.val) D θ := by
  have := he.discreteTopology hL
  have := he.isZLattice hL
  have hs := InvertibleSheaf.isGloballyGenerated_iff_iSup_nonvanishingLocus_eq_top.1 hgen
  have hφ (z : V) : IsAnalyticFamilyAt (fun z ↦ (e z).toMul) z := by
    obtain ⟨-, -, -, h, -⟩ := isUniformization_complex_iff.1 he
    exact (h z).isAnalyticFamilyAt
  have heL (l : V) (hl : l ∈ L) : e l = 0 := by
    rw [← AddMonoidHom.mem_ker, hL, Submodule.mem_toAddSubgroup]
    exact hl
  choose v' hv' using fun g : Points (R := ℂ) A.hom ↦
    Scheme.Hom.exists_isHomogeneousCoordinates_of_isLocalRing g.val N id
  let v (g : Points (R := ℂ) A.hom) (i : Γ(N.obj, ⊤)) : ℂ :=
    (Scheme.ΓSpecIso (.of ℂ)).hom (v' g i)
  have hv (g : Points (R := ℂ) A.hom) : g.val.IsHomogeneousCoordinates N.obj id fun i ↦
      (Scheme.ΓSpecIso (.of ℂ)).inv (v g i) := by
    simpa [v] using hv' g
  have hex (g : Points (R := ℂ) A.hom) : ∃ i, v g i ≠ 0 := by
    obtain ⟨i, hi⟩ := (hv g).exists_isUnit_of_isLocalRing hs
    exact ⟨i, fun h0 ↦ by rw [h0, map_zero] at hi; exact not_isUnit_zero hi⟩
  choose idx hidx using hex
  obtain ⟨C, hC0, hC⟩ := hN.exists_ne_zero_analyticAt_mul_div hv
  obtain ⟨σ₀, D, hσ, hσ0, hσL⟩ := exists_appellHumbertData_of_analyticAt (e := e) heL
    (Φ := fun x y ↦ v y.toMul (idx x.toMul))
    (C := fun x y ↦ C x.toMul y.toMul * v 1 (idx 1) ^ 2)
    (fun z ↦ (eventually_isUnit_of_isHomogeneousCoordinates Units.isOpen (hφ z).continuousAt
      (fun w ↦ hv (e w).toMul) (isUnit_iff_ne_zero.2 (hidx _))).mono fun _ h ↦ h.ne_zero)
    (fun z ↦ (hφ z).analyticAt_div_of_isHomogeneousCoordinates (fun w ↦ hv (e w).toMul)
      (hidx _) _)
    (fun x y ↦ mul_ne_zero (hC0 _ _) (pow_ne_zero 2 (hidx 1)))
    (fun a b ↦ by
      refine (hC (fun p ↦ (e p.1).toMul) (fun p ↦ (e p.2).toMul) (a, b)
        (IsAnalyticFamilyAt.comp_analyticAt (φ := fun z ↦ (e z).toMul) (g := Prod.fst)
          (q := (a, b)) (hφ a) analyticAt_fst)
        (IsAnalyticFamilyAt.comp_analyticAt (φ := fun z ↦ (e z).toMul) (g := Prod.snd)
          (q := (a, b)) (hφ b) analyticAt_snd)
        (idx (e a).toMul) (idx (e b).toMul) (idx (e (a + b)).toMul) (idx (e (a - b)).toMul)
        (idx 1) (hidx _) (hidx _)).congr (.of_forall fun p ↦ ?_)
      simp only [map_add, map_sub, toMul_add, toMul_sub]
      ring)
  refine ⟨D, fun z i ↦ σ₀ z * v (e z).toMul i,
    hasThetaCoordinates_of_analyticAt_mul (φ := fun z ↦ (e z).toMul) hφ (fun z ↦ hv _) hσ0
      (fun z ↦ ⟨idx (e z).toMul, hidx _, hσ z⟩) fun l z i ↦ ?_⟩
  rw [map_add, heL l l.property, add_zero, hσL, mul_assoc]

/-- **Projective embeddings are given by theta functions.** Let `e : V → A(ℂ)` be a
uniformisation of the complex points of a group scheme `A` over a ring `k` with an algebra
structure on `ℂ`, with kernel `L`, and let `N` be a line bundle on `A` whose class satisfies the
parallelogram law, with sections `s i` without common zero whose morphism to projective space
over `k` is a monomorphism, as for a projective embedding. Then there are
Appell–Humbert data `D` for `L` with positive Riemann form and functions `θ` such that `N` has
theta coordinates `θ` of type `D` along `e` for the sections `s`. -/
theorem exists_isPositive_hasThetaCoordinates_of_isUniformization {I : Type}
    {s : I → Γ(N.obj, ⊤)} (he : IsUniformization e) (hL : e.ker = L.toAddSubgroup)
    (hN : (LineBundleClass.mk N).ParallelogramLaw)
    (hs : ⨆ i, N.obj.nonvanishingLocus (s i) = ⊤)
    [Mono (N.projectiveMap s ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop).hom hs)] :
    ∃ (D : AppellHumbertData L) (θ : V → I → ℂ), D.IsPositive ∧
      HasThetaCoordinates N.obj s (fun z ↦ (e z).toMul.val) D θ := by
  have := he.discreteTopology hL
  have := he.isZLattice hL
  obtain ⟨D, θ, hθ⟩ := exists_hasThetaCoordinates_of_isUniformization he hL hN <|
    InvertibleSheaf.isGloballyGenerated_iff_iSup_nonvanishingLocus_eq_top.2 <| top_unique <|
      hs.ge.trans <| iSup_le fun i ↦ le_iSup (fun t ↦ N.obj.nonvanishingLocus t) (s i)
  have h : HasThetaCoordinates N.obj s (fun z ↦ (e z).toMul.val) D fun z ↦ θ z ∘ s :=
    hθ.comp_sections s
  refine ⟨D, _, h.isPositive 0 fun z w h0 hz ↦ ?_, h⟩
  have hval : (e z).toMul.val = (e 0).toMul.val :=
    N.eq_of_isHomogeneousCoordinates_of_comp_eq hs A.hom
      ((e z).toMul.property.trans (e 0).toMul.property.symm) hz h0
  have hz0 : z ∈ e.ker := AddMonoidHom.mem_ker.2 <| by
    rw [map_zero] at hval
    exact Additive.toMul.injective (Subtype.ext hval)
  rw [sub_zero, ← Submodule.mem_toAddSubgroup, ← hL]
  exact hz0

end TauCeti.AlgebraicGeometry
