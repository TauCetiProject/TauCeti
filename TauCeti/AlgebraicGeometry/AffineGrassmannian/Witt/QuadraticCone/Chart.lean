/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.QuadraticCone.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Schubert.Bound
import TauCeti.Algebra.CharP.Lemmas

/-!
# The quadratic cone chart of the Witt vector affine Grassmannian of `GL₂`

Let `p` be a prime. This file describes the bounded piece `Gr_{≤(2,0)}` of the Witt vector affine
Grassmannian of `GL₂` near the lattice `p W(A)²`. The points `(x, y, z)` of the quadratic cone
`x ^ 2 = y z` over perfect rings `A` with `p = 0` embed in it, through the lattices spanned by the
columns of `!![p + [x], -[y]; [z], p - [x]]` (`TauCeti.AffineGrassmannian.quadraticConeChart`), and
the vertex goes to `p W(A)²` (`TauCeti.AffineGrassmannian.mem_quadraticConeLattice_zero`).

The image is an open condition on the lattices spanned by the columns of a matrix `X` with
determinant `p ^ 2` times a unit: it is the non-vanishing locus of the ideal
`TauCeti.AffineGrassmannian.teichmullerMinorsIdeal X`
(`TauCeti.AffineGrassmannian.exists_ideal_map_mem_range_quadraticConeChart_iff`). Over a perfect
field `k`, a lattice `Λ` in `Gr_{≤(2,0)}(k)` is either the vertex `p W(k)²`, or the quotient
`W(k)² ⧸ Λ` is isomorphic to `W(k) ⧸ (p ^ 2)`, that is, `Λ` has exact type `(2,0)`
(`TauCeti.AffineGrassmannian.eq_quadraticConeLattice_zero_or_nonempty_linearEquiv`). So the
quadratic cone and the locus of exact type `(2,0)` cover the points of `Gr_{≤(2,0)}` over perfect
fields.

The openness statement is for lattices of determinant `p ^ 2` which are free over `W(A)`; lattices
which are only projective are not treated here.

## Main declarations

* `TauCeti.AffineGrassmannian.quadraticConeFunctor p`: the points of the quadratic cone over perfect
  rings in which `p = 0`.
* `TauCeti.AffineGrassmannian.quadraticConeLattice p v`: the lattice attached to a cone point.
* `TauCeti.AffineGrassmannian.mem_quadraticConeLattice`: this lattice is spanned by the columns of
  the matrix attached to the point.
* `TauCeti.AffineGrassmannian.mem_quadraticConeLattice_zero`: the lattice of the vertex is
  `p W(R)²`.
* `TauCeti.AffineGrassmannian.exists_quadraticConeLattice_eq_iff_teichmullerMinorsIdeal_eq_top`:
  the lattice spanned by the columns of a matrix `X` with determinant `p ^ 2` times a unit comes
  from a cone point exactly when `teichmullerMinorsIdeal X` is the unit ideal.
* `TauCeti.AffineGrassmannian.quadraticConeChart p`: the natural map from the quadratic cone to
  lattices, injective by `TauCeti.AffineGrassmannian.quadraticConeChart_app_injective` and with
  values in `Gr_{≤(2,0)}` by
  `TauCeti.AffineGrassmannian.quadraticConeLattice_mem_schubertWittLatticeSubfunctor`.

## References

* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math.
  185 (2017), Appendix B, B.10–B.11.
-/

public section

open CategoryTheory Matrix WittVector

namespace TauCeti.AffineGrassmannian

open ProjectiveLattice

universe u

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => WittVector p

section Lattice

variable {R S : Type*} [CommRing R] [CommRing S]
  [FaithfulSMul (WittVector p R) (Localization.Away (p : WittVector p R))]
  [FaithfulSMul (WittVector p S) (Localization.Away (p : WittVector p S))]

variable (p) in
/-- The lattice attached to a point `(x, y, z)` of the quadratic cone: the span of the columns of
`!![p + [x], -[y]; [z], p - [x]]`. -/
noncomputable def quadraticConeLattice (v : quadraticCone R) :
    ProjectiveLattice (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2 → Localization.Away (p : 𝕎 R)) :=
  (isUnit_map_of_mem_detLocus (f := algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R)))
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 R))
    (quadraticConeMatrix_mem_detLocus v.property)).unit •
      standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2)

/-- The lattice attached to a cone point is `g • W(R)²` for the image `g` of the matrix attached to
the point. -/
theorem quadraticConeLattice_eq_smul (v : quadraticCone R)
    {g : GL (Fin 2) (Localization.Away (p : 𝕎 R))}
    (hg : (quadraticConeMatrix p (v : Fin 3 → R)).map
      (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) = g) :
    quadraticConeLattice p v = g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2) := by
  rw [quadraticConeLattice]
  congr 1
  exact Units.ext hg

/-- The matrix attached to a cone point becomes invertible in `W(R)[1/p]`, and the lattice attached
to the point is the image of `W(R)²` under it. -/
theorem exists_quadraticConeLattice_eq_smul (v : quadraticCone R) :
    ∃ g : GL (Fin 2) (Localization.Away (p : 𝕎 R)),
      (quadraticConeMatrix p (v : Fin 3 → R)).map
        (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) = g ∧
      quadraticConeLattice p v = g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2) :=
  have h := (isUnit_map_of_mem_detLocus (f := algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R)))
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 R))
    (quadraticConeMatrix_mem_detLocus v.property)).unit_spec.symm
  ⟨_, h, quadraticConeLattice_eq_smul v h⟩

/-- The lattice attached to a cone point consists of the products of the matrix attached to the
point with the vectors of the standard lattice. -/
theorem mem_quadraticConeLattice {v : quadraticCone R} {x : Fin 2 → Localization.Away (p : 𝕎 R)} :
    x ∈ quadraticConeLattice p v ↔ ∃ y ∈ standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2),
      (quadraticConeMatrix p (v : Fin 3 → R)).map
        (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) *ᵥ y = x := by
  obtain ⟨g, hg, h⟩ := exists_quadraticConeLattice_eq_smul (p := p) v
  rw [h, hg, ← mem_toSubmodule, toSubmodule_GL_smul]
  simp [Submodule.mem_map]

/-- The vertex of the cone goes to the lattice `p W(R)²`. -/
theorem mem_quadraticConeLattice_zero {x : Fin 2 → Localization.Away (p : 𝕎 R)} :
    x ∈ quadraticConeLattice p (⟨0, zero_mem_quadraticCone⟩ : quadraticCone R) ↔
      ∃ y ∈ standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2), (p : 𝕎 R) • y = x := by
  have h (y : Fin 2 → Localization.Away (p : 𝕎 R)) : (p : Matrix (Fin 2) (Fin 2) (𝕎 R)).map
      (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) *ᵥ y = (p : 𝕎 R) • y := by
    rw [Matrix.map_natCast (map_zero _), map_natCast]
    ext i
    simp [mulVec_diagonal, Algebra.smul_def]
  simp only [mem_quadraticConeLattice, quadraticConeMatrix_zero, h]

/-- The lattice attached to a cone point has determinant `p ^ 2`. -/
theorem hasDeterminant_quadraticConeLattice (v : quadraticCone R) :
    (quadraticConeLattice p v).HasDeterminant ((p : 𝕎 R) ^ 2) := by
  obtain ⟨g, hg, h⟩ := exists_quadraticConeLattice_eq_smul (p := p) v
  rw [h]
  exact hasDeterminant_GL_smul_standard_iff.mpr
    ⟨quadraticConeMatrix p v, hg, by rw [det_quadraticConeMatrix v.property]⟩

/-- The lattice attached to a cone point is natural in the ring. -/
@[simp]
theorem awayNatCastBaseChange_quadraticConeLattice (f : R →+* S) (v : quadraticCone R) :
    (quadraticConeLattice p v).awayNatCastBaseChange (WittVector.map f) =
      quadraticConeLattice p ⟨f ∘ v, comp_mem_quadraticCone f v.property⟩ := by
  rw [quadraticConeLattice, awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard,
    eq_comm]
  apply quadraticConeLattice_eq_smul
  rw [← quadraticConeMatrix_map]
  ext i j
  simp [-quadraticConeMatrix_map]

variable [CharP R p] [PerfectRing R p]

/-- **The lattices of the quadratic cone chart.** Let `X` be a matrix over `W(R)` whose determinant
is `p ^ 2` times a unit. The lattice spanned by the columns of `X` comes from a point of the
quadratic cone exactly when `teichmullerMinorsIdeal X` is the unit ideal. -/
theorem exists_quadraticConeLattice_eq_iff_teichmullerMinorsIdeal_eq_top
    {X : Matrix (Fin 2) (Fin 2) (𝕎 R)}
    (hX : X ∈ detLocus (Fin 2) (p : 𝕎 R) 2) {g : GL (Fin 2) (Localization.Away (p : 𝕎 R))}
    (hg : X.map (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) = g) :
    (∃ v : quadraticCone R, quadraticConeLattice p v =
      g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2)) ↔ teichmullerMinorsIdeal X = ⊤ := by
  rw [← exists_quadraticConeMatrix_mul_eq_iff_teichmullerMinorsIdeal_eq_top hX, Subtype.exists]
  refine exists_congr fun v ↦ (exists_congr fun hv ↦ ?_).trans exists_prop
  obtain ⟨g', hg', h⟩ := exists_quadraticConeLattice_eq_smul (p := p) ⟨v, hv⟩
  rw [h]
  exact smul_standard_eq_smul_standard_iff_exists_mul_eq hg' hg

/-- Distinct points of the quadratic cone give distinct lattices. -/
theorem quadraticConeLattice_injective :
    Function.Injective (quadraticConeLattice p (R := R)) := by
  intro v v' h
  obtain ⟨g, hg, hv⟩ := exists_quadraticConeLattice_eq_smul (p := p) v
  obtain ⟨g', hg', hv'⟩ := exists_quadraticConeLattice_eq_smul (p := p) v'
  rw [hv, hv'] at h
  obtain ⟨γ, hγ⟩ := (smul_standard_eq_smul_standard_iff_exists_mul_eq hg hg').mp h
  exact Subtype.ext (eq_of_quadraticConeMatrix_mul_eq_mul v.property v'.property 1
    (hγ.trans (Matrix.mul_one _).symm))

end Lattice

section Field

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- **The quadratic cone and the locus of exact type `(2,0)` cover.** Over a perfect field `k`, let
`Λ ⊆ W(k)²` be a lattice of determinant `p ^ 2`. Either `Λ = p W(k)²`, which is the lattice of the
vertex of the cone (`TauCeti.AffineGrassmannian.mem_quadraticConeLattice_zero`), or `W(k)² ⧸ Λ` is
isomorphic to `W(k) ⧸ (p ^ 2)`. -/
theorem eq_quadraticConeLattice_zero_or_nonempty_linearEquiv
    {Λ : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (Fin 2 → Localization.Away (p : 𝕎 k))} (hΛ : Λ.HasDeterminant ((p : 𝕎 k) ^ 2)) :
    Λ = quadraticConeLattice p ⟨0, zero_mem_quadraticCone⟩ ∨
      Nonempty (RelQuotient (standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin 2)) Λ ≃ₗ[𝕎 k]
        𝕎 k ⧸ Ideal.span {(p : 𝕎 k) ^ 2}) := by
  refine (hΛ.isBoundedBy_or_nonempty_linearEquiv (WittVector.irreducible p)).imp_left fun hb ↦ ?_
  rw [pow_one] at hb
  -- The vertex lattice `p W(k)²` is contained in `Λ` and has the same determinant.
  refine ((hasDeterminant_quadraticConeLattice _).eq_of_le hΛ fun x hx ↦ ?_).symm
  obtain ⟨y, hy, rfl⟩ := mem_quadraticConeLattice_zero.mp hx
  exact (isBoundedBy_iff.mp hb).1 y hy

end Field

section Functor

variable (p) in
/-- The functor of points of the quadratic cone `x ^ 2 = y z` on perfect rings in which `p = 0`. An
abbreviation so that its values are subtypes of triples. -/
abbrev quadraticConeFunctor : (isPerfectFpAlgebra.{u} p).FullSubcategory ⥤ Type u where
  obj A := quadraticCone A.obj
  map f := ↾fun v ↦ ⟨f.hom.hom ∘ v.val, comp_mem_quadraticCone f.hom.hom v.property⟩

variable (p) in
/-- **The quadratic cone chart.** The natural map from the quadratic cone to Witt vector lattices of
rank two, sending `(x, y, z)` to the span of the columns of `!![p + [x], -[y]; [z], p - [x]]`. -/
noncomputable def quadraticConeChart :
    quadraticConeFunctor.{u} p ⟶ perfectWittLatticeFunctor p 2 where
  app A := ↾fun v ↦ quadraticConeLattice p v
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    intro v
    exact (awayNatCastBaseChange_quadraticConeLattice f.hom.hom v).symm

variable {A : (isPerfectFpAlgebra.{u} p).FullSubcategory}

/-- The quadratic cone chart on points over a coefficient ring. -/
@[simp]
theorem quadraticConeChart_app (v : quadraticCone A.obj) :
    dsimp% (quadraticConeChart p).app A v = quadraticConeLattice p v :=
  (rfl)

/-- The quadratic cone chart is injective on points. -/
theorem quadraticConeChart_app_injective :
    Function.Injective ((quadraticConeChart p).app A) := by
  obtain ⟨_, hA⟩ := isPerfectFpAlgebra_iff.mp A.property
  rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out hA with _ | _
  · exact fun v v' _ ↦ Subtype.ext (Subsingleton.elim _ _)
  · exact quadraticConeLattice_injective

/-- The quadratic cone chart takes values in the bounded piece `Gr_{≤(2,0)}`. -/
theorem quadraticConeLattice_mem_schubertWittLatticeSubfunctor
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} (v : quadraticCone A.obj) :
    (quadraticConeLattice p v : (wittLatticeFunctor p 2).obj A) ∈
      (schubertWittLatticeSubfunctor p 2 ![2, 0]).obj A := by
  have h : ![2, 0] = Pi.single (0 : Fin 2) 2 := by
    ext i
    fin_cases i <;> simp
  rw [h]
  exact mem_schubertWittLatticeSubfunctor_of_hasDeterminant
    (hasDeterminant_quadraticConeLattice v) 0

/-- **The quadratic cone chart is open on free lattices.** Let `Λ` be a lattice of determinant
`p ^ 2` in `W(A)[1/p]²` which is free over `W(A)`. There is an ideal `I` of `A` such that a map
`A → B` of perfect rings carries `Λ` into the image of the quadratic cone exactly when `I`
generates the unit ideal of `B`. -/
theorem exists_ideal_map_mem_range_quadraticConeChart_iff
    {Λ : ProjectiveLattice (𝕎 A.obj) (Localization.Away (p : 𝕎 A.obj))
      (Fin 2 → Localization.Away (p : 𝕎 A.obj))}
    [Module.Free (𝕎 A.obj) Λ.toSubmodule] (hΛ : Λ.HasDeterminant ((p : 𝕎 A.obj) ^ 2)) :
    ∃ I : Ideal A.obj, ∀ {B : (isPerfectFpAlgebra.{u} p).FullSubcategory} (f : A ⟶ B),
      (perfectWittLatticeFunctor p 2).map f Λ ∈ Set.range ((quadraticConeChart p).app B) ↔
        I.map f.hom.hom = ⊤ := by
  -- Over the zero ring there is one lattice, and it is in the image.
  have h₀ {B : (isPerfectFpAlgebra.{u} p).FullSubcategory} [Subsingleton B.obj] (f : A ⟶ B)
      (I : Ideal A.obj) : (perfectWittLatticeFunctor p 2).map f Λ ∈
        Set.range ((quadraticConeChart p).app B) ↔ I.map f.hom.hom = ⊤ :=
    iff_of_true ⟨(⟨0, zero_mem_quadraticCone⟩ : quadraticCone B.obj), Subsingleton.elim _ _⟩
      (Subsingleton.elim _ _)
  obtain ⟨_, hA⟩ := isPerfectFpAlgebra_iff.mp A.property
  rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out hA with _ | _
  · exact ⟨⊤, fun {B} f ↦ have := f.hom.hom.codomain_trivial; h₀ f ⊤⟩
  obtain ⟨g, rfl⟩ := (exists_GL_smul_standard_eq_iff (Submonoid.powers (p : 𝕎 A.obj)) Λ).mpr ‹_›
  obtain ⟨X, hX, hdX⟩ := hasDeterminant_GL_smul_standard_iff.mp hΛ
  refine ⟨teichmullerMinorsIdeal X, fun {B} f ↦ ?_⟩
  obtain ⟨_, hB⟩ := isPerfectFpAlgebra_iff.mp B.property
  rcases subsingleton_or_charP_of_natCast_eq_zero Fact.out hB with _ | _
  · exact h₀ f _
  have hXB := map_mem_detLocus (WittVector.map f.hom.hom) (mem_detLocus_iff_associated.mpr hdX)
  rw [map_natCast] at hXB
  rw [← teichmullerMinorsIdeal_map,
    ← exists_quadraticConeLattice_eq_iff_teichmullerMinorsIdeal_eq_top hXB
      (g := GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f.hom.hom)) g)
        (by ext i j; simp [← hX]), perfectWittLatticeFunctor_map_apply,
    awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard]
  exact Set.mem_range.trans (exists_congr fun v ↦ (quadraticConeChart_app v).congr_left)

end Functor

end TauCeti.AffineGrassmannian
