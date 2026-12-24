/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.Perfect
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.QuadraticCone.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Witt.SchubertBound
import TauCeti.RingTheory.Perfect.Basic

/-!
# The quadratic cone chart of the Witt vector affine Grassmannian of `GL₂`

Let `p` be a prime. This file describes the bounded piece `Gr_{≤(2,0)}` of the Witt vector affine
Grassmannian of `GL₂` near the lattice `p W(A)²`. The points `(x, y, z)` of the quadratic cone
`x ^ 2 = y z` over perfect rings `A` with `p = 0` embed in it, through the lattices spanned by the
columns of `!![p + [x], -[y]; [z], p - [x]]` (`TauCeti.AffineGrassmannian.quadraticConeChart`), and
the vertex goes to `p W(A)²`.

The image is an open condition on the lattices spanned by the columns of a matrix `X`: it is the
non-vanishing locus of the ideal `TauCeti.AffineGrassmannian.quadraticConeIdeal X`
(`TauCeti.AffineGrassmannian.exists_ideal_map_mem_range_quadraticConeChart_iff`). Over a perfect
field `k`, a lattice `Λ` in `Gr_{≤(2,0)}(k)` is either the vertex `p W(k)²`, or the quotient
`W(k)² ⧸ Λ` is isomorphic to `W(k) ⧸ (p ^ 2)`, that is, `Λ` has exact type `(2,0)`
(`TauCeti.AffineGrassmannian.eq_quadraticConeLattice_zero_or_nonempty_linearEquiv`). So the
quadratic cone and the locus of exact type `(2,0)` cover the points of `Gr_{≤(2,0)}` over perfect
fields.

The openness statement is for lattices which are free over `W(A)`; lattices which are only
projective are not treated here.

## Main declarations

* `TauCeti.AffineGrassmannian.quadraticConeFunctor p`: the points of the quadratic cone over perfect
  rings in which `p = 0`.
* `TauCeti.AffineGrassmannian.quadraticConeLattice p v`: the lattice attached to a cone point.
* `TauCeti.AffineGrassmannian.exists_quadraticConeLattice_eq_iff`: the lattice spanned by the
  columns of a matrix `X` with determinant `p ^ 2` times a unit comes from a cone point exactly when
  `quadraticConeIdeal X` is the unit ideal.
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

/-- The lattice attached to a cone point has determinant `p ^ 2`. -/
theorem hasDeterminant_quadraticConeLattice (v : quadraticCone R) :
    (quadraticConeLattice p v).HasDeterminant ((p : 𝕎 R) ^ 2) :=
  hasDeterminant_GL_smul_standard_iff.mpr
    ⟨quadraticConeMatrix p v, rfl, by rw [det_quadraticConeMatrix v.property]⟩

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
quadratic cone exactly when `quadraticConeIdeal X` is the unit ideal. -/
theorem exists_quadraticConeLattice_eq_iff {X : Matrix (Fin 2) (Fin 2) (𝕎 R)}
    (hX : X ∈ detLocus (Fin 2) (p : 𝕎 R) 2) {g : GL (Fin 2) (Localization.Away (p : 𝕎 R))}
    (hg : X.map (algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R))) = g) :
    (∃ v : quadraticCone R, quadraticConeLattice p v =
      g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2)) ↔ quadraticConeIdeal X = ⊤ := by
  rw [← exists_quadraticConeMatrix_mul_eq_iff_quadraticConeIdeal hX, Subtype.exists]
  refine exists_congr fun v ↦ (exists_congr fun hv ↦ ?_).trans exists_prop
  exact smul_standard_eq_smul_standard_iff_exists_mul_eq rfl hg

/-- Distinct points of the quadratic cone give distinct lattices. -/
theorem quadraticConeLattice_injective :
    Function.Injective (quadraticConeLattice p (R := R)) := by
  intro v v' h
  obtain ⟨γ, hγ⟩ := (smul_standard_eq_smul_standard_iff_exists_mul_eq rfl rfl).mp h
  exact Subtype.ext (eq_of_quadraticConeMatrix_mul_eq_mul v.property v'.property 1
    (hγ.trans (Matrix.mul_one _).symm))

/-- The vertex of the cone goes to `p W(R)²`, in the following form: a free lattice of determinant
`p ^ 2` which contains `p W(R)²` is the lattice attached to the vertex. -/
theorem smul_standard_eq_quadraticConeLattice_zero {g : GL (Fin 2) (Localization.Away (p : 𝕎 R))}
    (hd : (g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2)).HasDeterminant
      ((p : 𝕎 R) ^ 2))
    (hp : ∀ v ∈ standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2),
      (p : 𝕎 R) • v ∈ g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2)) :
    g • standard (𝕎 R) (Localization.Away (p : 𝕎 R)) (Fin 2) =
      quadraticConeLattice p ⟨0, by simp⟩ := by
  obtain ⟨X, hX, hdX⟩ := hasDeterminant_GL_smul_standard_iff.mp hd
  -- The matrix `g⁻¹ * p` is integral, so `p = X * G` for a matrix `G` over `W(R)`.
  let u := (isUnit_map_of_mem_detLocus (f := algebraMap (𝕎 R) (Localization.Away (p : 𝕎 R)))
    (IsLocalization.Away.algebraMap_isUnit (p : 𝕎 R))
    (quadraticConeMatrix_mem_detLocus (v := (0 : Fin 3 → R)) (by simp))).unit
  have hu (y : Fin 2 → Localization.Away (p : 𝕎 R)) : u.val *ᵥ y = (p : 𝕎 R) • y := by
    rw [IsUnit.unit_spec, quadraticConeMatrix_zero, Matrix.map_natCast (map_zero _), map_natCast]
    ext i
    simp [mulVec_diagonal, Algebra.smul_def]
  obtain ⟨G, hG⟩ := (smul_standard_le_standard_iff (B := 𝕎 R) (g := g⁻¹ * u)).mp <| by
    rw [mul_smul, ← ProjectiveLattice.smul_le_smul_iff g, smul_inv_smul]
    intro y hy
    have := hp _ (mem_GL_smul.mp hy)
    rwa [← hu, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec] at this
  have hXG : X * G = quadraticConeMatrix p (0 : Fin 3 → R) := by
    refine Matrix.map_injective (FaithfulSMul.algebraMap_injective (𝕎 R)
      (Localization.Away (p : 𝕎 R))) ?_
    beta_reduce
    rw [Matrix.map_mul, hX, hG, ← Units.val_mul, mul_inv_cancel_left, IsUnit.unit_spec]
  refine (smul_standard_eq_smul_standard_iff_exists_mul_eq hX rfl).mpr
    ⟨GeneralLinearGroup.mk'' G (isUnit_det_of_mul_mem_detLocus p_mem_nonZeroDivisors
      (mem_detLocus_iff_associated.mpr hdX) ?_), hXG⟩
  rw [hXG]
  exact quadraticConeMatrix_mem_detLocus (by simp)

end Lattice

section Field

variable {k : Type*} [Field k] [CharP k p] [PerfectRing k p]

/-- **The quadratic cone and the locus of exact type `(2,0)` cover.** Over a perfect field `k`, let
`Λ ⊆ W(k)²` be a lattice of determinant `p ^ 2`. Either `Λ = p W(k)²`, which is the lattice of the
vertex of the cone, or `W(k)² ⧸ Λ` is isomorphic to `W(k) ⧸ (p ^ 2)`. -/
theorem eq_quadraticConeLattice_zero_or_nonempty_linearEquiv
    {Λ : ProjectiveLattice (𝕎 k) (Localization.Away (p : 𝕎 k))
      (Fin 2 → Localization.Away (p : 𝕎 k))} (hΛ : Λ.HasDeterminant ((p : 𝕎 k) ^ 2)) :
    Λ = quadraticConeLattice p ⟨0, by simp⟩ ∨
      Nonempty (RelQuotient (standard (𝕎 k) (Localization.Away (p : 𝕎 k)) (Fin 2)) Λ ≃ₗ[𝕎 k]
        𝕎 k ⧸ Ideal.span {(p : 𝕎 k) ^ 2}) := by
  obtain ⟨ν, ⟨f⟩⟩ := exists_linearEquiv_relQuotient_standard (Submonoid.powers (p : 𝕎 k)) Λ
  have hν : 2 = ν 0 + ν 1 := by
    have h := (hasQuotientTypeLE_single_iff (WittVector.irreducible p) (0 : Fin 2)).mpr hΛ
    simpa using ((hasQuotientTypeLE_iff_sum_min_le hΛ.le_standard f).mp h).1
  have hp : IsLocalRing.maximalIdeal (𝕎 k) ^ 2 = Ideal.span {(p : 𝕎 k) ^ 2} := by
    rw [(WittVector.irreducible p).maximalIdeal_eq, Ideal.span_singleton_pow]
  obtain h | h | h : (ν 0 = 1 ∧ ν 1 = 1) ∨ (ν 0 = 2 ∧ ν 1 = 0) ∨ (ν 0 = 0 ∧ ν 1 = 2) := by lia
  · left
    have hb := ((hasQuotientTypeLE_iff_sum_min_le (μ := ν) hΛ.le_standard f).mpr
      ⟨rfl, fun _ ↦ le_rfl⟩).isBoundedBy (m := 1) (r := (p : 𝕎 k))
      (Fin.forall_fin_two.mpr ⟨h.1.le, h.2.le⟩) (by
        rw [pow_one, (WittVector.irreducible p).maximalIdeal_eq]
        exact Ideal.mem_span_singleton_self _)
    obtain ⟨g, rfl⟩ := exists_GL_smul_standard_eq (Submonoid.powers (p : 𝕎 k)) Λ
    exact smul_standard_eq_quadraticConeLattice_zero hΛ (isBoundedBy_iff.mp hb).1
  · right
    have : Subsingleton (𝕎 k ⧸ IsLocalRing.maximalIdeal (𝕎 k) ^ ν 1) := by simp [h.2]
    have := uniqueOfSubsingleton (0 : 𝕎 k ⧸ IsLocalRing.maximalIdeal (𝕎 k) ^ ν 1)
    exact ⟨(f.trans (LinearEquiv.piFinTwo _ _)).trans <| LinearEquiv.prodUnique.trans <|
      Submodule.quotEquivOfEq _ _ (by rw [h.1, hp])⟩
  · right
    have : Subsingleton (𝕎 k ⧸ IsLocalRing.maximalIdeal (𝕎 k) ^ ν 0) := by simp [h.1]
    have := uniqueOfSubsingleton (0 : 𝕎 k ⧸ IsLocalRing.maximalIdeal (𝕎 k) ^ ν 0)
    exact ⟨(f.trans (LinearEquiv.piFinTwo _ _)).trans <| LinearEquiv.uniqueProd.trans <|
      Submodule.quotEquivOfEq _ _ (by rw [h.2, hp])⟩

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

/-- The coefficient rings are of characteristic `p` or zero. -/
private theorem subsingleton_or_charP (A : (isPerfectFpAlgebra.{u} p).FullSubcategory) :
    Subsingleton A.obj ∨ CharP A.obj p := by
  rcases subsingleton_or_nontrivial A.obj with h | h
  · exact .inl h
  · exact .inr <| (CharP.charP_iff_prime_eq_zero Fact.out).mpr
      (isPerfectFpAlgebra_iff.mp A.property).2

/-- The quadratic cone chart is injective on points. -/
theorem quadraticConeChart_app_injective :
    Function.Injective ((quadraticConeChart p).app A) := by
  have := (isPerfectFpAlgebra_iff.mp A.property).1
  rcases subsingleton_or_charP A with _ | _
  · exact fun v v' _ ↦ Subtype.ext (Subsingleton.elim _ _)
  · exact quadraticConeLattice_injective

/-- The quadratic cone chart takes values in the bounded piece `Gr_{≤(2,0)}`. -/
theorem quadraticConeLattice_mem_schubertWittLatticeSubfunctor
    {A : (isReducedFpAlgebra.{u} p).FullSubcategory} (v : quadraticCone A.obj) :
    (quadraticConeLattice p v : (wittLatticeFunctor p 2).obj A) ∈
      (schubertWittLatticeSubfunctor p 2 ![2, 0]).obj A := by
  have h : ![2, 0] = Pi.single (0 : Fin 2) 2 := by
    ext i
    fin_cases i <;> rfl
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
        Set.range ((quadraticConeChart p).app B) ↔ I.map f.hom.hom = ⊤ := by
    have : Subsingleton (𝕎 B.obj) := ⟨fun x y ↦ WittVector.ext fun n ↦ Subsingleton.elim _ _⟩
    have : Subsingleton (Localization.Away (p : 𝕎 B.obj)) :=
      Module.subsingleton (𝕎 B.obj) _
    have : Subsingleton (ProjectiveLattice (𝕎 B.obj) (Localization.Away (p : 𝕎 B.obj))
      (Fin 2 → Localization.Away (p : 𝕎 B.obj))) := inferInstance
    exact iff_of_true ⟨(⟨0, by simp⟩ : quadraticCone B.obj), this.elim _ _⟩ (Subsingleton.elim _ _)
  have := (isPerfectFpAlgebra_iff.mp A.property).1
  rcases subsingleton_or_charP A with _ | _
  · exact ⟨⊤, fun {B} f ↦ have := f.hom.hom.codomain_trivial; h₀ f ⊤⟩
  obtain ⟨g, rfl⟩ := (exists_GL_smul_standard_eq_iff (Submonoid.powers (p : 𝕎 A.obj)) Λ).mpr ‹_›
  obtain ⟨X, hX, hdX⟩ := hasDeterminant_GL_smul_standard_iff.mp hΛ
  refine ⟨quadraticConeIdeal X, fun {B} f ↦ ?_⟩
  have := (isPerfectFpAlgebra_iff.mp B.property).1
  rcases subsingleton_or_charP B with _ | _
  · exact h₀ f _
  have hXB := map_mem_detLocus (WittVector.map f.hom.hom) (mem_detLocus_iff_associated.mpr hdX)
  rw [map_natCast] at hXB
  rw [← quadraticConeIdeal_map, ← exists_quadraticConeLattice_eq_iff hXB
    (g := GeneralLinearGroup.map (Localization.awayNatCastMap p (WittVector.map f.hom.hom)) g)
      (by ext i j; simp [← hX]), perfectWittLatticeFunctor_map_apply,
    awayNatCastBaseChange_GL_smul, awayNatCastBaseChange_standard]
  rfl

end Functor

end TauCeti.AffineGrassmannian
