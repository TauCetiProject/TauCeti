/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.Bialgebra.Polynomial
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.ComapRegular
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.AdjoinRoot
import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
import TauCeti.AlgebraicGeometry.GroupScheme.RootsOfUnity.Points
import TauCeti.RingTheory.PrincipalIdealDomain.Basic

/-!
# Orbits of `1` on the affine line under scaling

The affine line `𝔸¹ = Spec R[X]` is a monoid scheme under multiplication, since `X` is group-like in
the bialgebra `R[X]`. A group-like element `a` of a commutative bialgebra `H` gives a homomorphism
`χ` from `Spec H` to this monoid, on which the coordinate `X` takes the value `a`, and `Spec H` acts
on the line by `g • t = χ(g) t`. The orbit morphism of the point `1` is `χ` itself.

For the group scheme `μₙ` of `n`-th roots of unity acting by multiplication, the orbit of `1` is the
closed subset `Xⁿ = 1`. Its points need not be rational over the base: over `ℝ` the orbit of `1`
under `μ₃` has the two closed points `(X - 1)` and `(X² + X + 1)`, although `μ₃` has only one real
point. The preimage of this orbit in the complex line consists of the three cube roots of unity, the
translates of `1` by the complex points of `μ₃`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Polynomial
open Opposite TensorProduct TauCeti.RootsOfUnityGroup

universe u

namespace TauCeti.Examples.Scaling

noncomputable section

/-- The affine scheme `Spec A` over `Spec R`. -/
local notation "𝐒[" R ", " A "]" =>
  Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of R))

section GroupLike

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [Bialgebra R H] {a : H}

/-- The homomorphism from the monoid scheme `Spec H` to the affine line with its multiplication on
which the coordinate `X` takes the value `a`, for a group-like element `a` of `H`. -/
def toLine (ha : IsGroupLikeElem R a) : 𝐒[R, H] ⟶ 𝐒[R, R[X]] :=
  ((bialgSpec (.of R)).map (CommBialgCat.ofHom (aevalBialgHom ha)).op).hom

instance isMonHom_toLine (ha : IsGroupLikeElem R a) : IsMonHom (toLine ha) :=
  ((bialgSpec (.of R)).map (CommBialgCat.ofHom (aevalBialgHom ha)).op).isMonHom_hom

/-- The morphism of schemes underlying `toLine` is the spectrum of `X ↦ a`. -/
theorem toLine_left (ha : IsGroupLikeElem R a) :
    (toLine ha).left = Spec.map (CommRingCat.ofHom (aeval (R := R) a).toRingHom) := by
  rw [← toAlgHom_aevalBialgHom ha]
  -- By definition `bialgSpec` sends a homomorphism of bialgebras to a morphism whose underlying
  -- morphism of schemes is `Spec.map` of the underlying ring homomorphism.
  rfl

/-- The action of `Spec H` on the affine line by `g • t = χ(g) t`, where `χ = toLine ha` is the
homomorphism attached to a group-like element of `H`. -/
@[instance_reducible]
def scaling (ha : IsGroupLikeElem R a) : ModObj 𝐒[R, H] 𝐒[R, R[X]] :=
  (Mod.comapRegular (toLine ha)).mod

/-- A point `g` of `Spec H` acts on the points of the affine line as multiplication by its image
under `toLine`. -/
theorem scaling_smul (ha : IsGroupLikeElem R a) {T : Over (Spec (.of R))} (g : T ⟶ 𝐒[R, H])
    (t : T ⟶ 𝐒[R, R[X]]) : letI := scaling ha; g • t = (g ≫ toLine ha) * t :=
  smul_comapRegular (toLine ha) g t

/-- For the scaling action, the orbit morphism of the point `1` of the line is `toLine`. -/
theorem orbitMap_scaling_one (ha : IsGroupLikeElem R a) :
    letI := scaling ha
    orbitMap 𝐒[R, H] (1 : 𝟙_ _ ⟶ 𝐒[R, R[X]]) = toLine ha :=
  orbitMap_one_comapRegular (toLine ha)

/-- The unit of the multiplication of the affine line is the point `X = 1`. -/
theorem one_left :
    (1 : 𝟙_ (Over (Spec (.of R))) ⟶ 𝐒[R, R[X]]).left =
      Spec.map (CommRingCat.ofHom (aeval (R := R) (1 : R)).toRingHom) := by
  rw [← counitAlgHom_eq_aeval_one, ← MonObj.one_eq_one]
  exact one_spec_asOver_spec_left (R := .of R) (A := .of R[X])

end GroupLike

/-! ### The group schemes `μₙ` acting by multiplication -/

/-- The group scheme `μₙ` of `n`-th roots of unity over `Spec R`. -/
local notation "μ[" n ", " R "]" => 𝐒[R, MonoidAlgebra R (Multiplicative (ZMod n))]

/-- The action of `μₙ` on the affine line by multiplication. -/
@[instance_reducible]
def rootsOfUnityAction (R : Type u) [CommRing R] (n : ℕ) : ModObj μ[n, R] 𝐒[R, R[X]] :=
  scaling (a := MonoidAlgebra.single (generator n) (1 : R))
    (MonoidAlgebra.isGroupLikeElem_single_one (A := R) (generator n))

attribute [local instance] rootsOfUnityAction

/-- A point `ζ` of `μₙ` acts on the points of the affine line as multiplication by `ζ`, viewed as a
point of the line by means of the standard generator of the coordinate ring of `μₙ`. -/
theorem rootsOfUnityAction_smul {R : Type u} [CommRing R] {n : ℕ} {T : Over (Spec (.of R))}
    (ζ : T ⟶ μ[n, R]) (t : T ⟶ 𝐒[R, R[X]]) :
    ζ • t = (ζ ≫ toLine (MonoidAlgebra.isGroupLikeElem_single_one (A := R) (generator n))) * t :=
  scaling_smul _ ζ t

section RootsOfUnity

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- **The orbit of `1` under `μₙ`**, acting on the affine line over a commutative ring `R` by
multiplication, is the closed subset `Xⁿ = 1`. -/
theorem orbit_one_eq_zeroLocus :
    SchemeAction.orbit μ[n, R] (1 : 𝟙_ _ ⟶ 𝐒[R, R[X]]) =
      PrimeSpectrum.zeroLocus {(X ^ n - 1 : R[X])} := by
  let e := adjoinRootEquiv (R := R) n
  have h : aeval (R := R) (MonoidAlgebra.single (generator n) (1 : R)) =
      e.toAlgHom.comp (AdjoinRoot.mkₐ (X ^ n - 1 : R[X])) :=
    Polynomial.algHom_ext (by rw [aeval_X]; exact (adjoinRootEquiv_root n).symm)
  have hker : RingHom.ker (e.toAlgHom.comp (AdjoinRoot.mkₐ (X ^ n - 1 : R[X]))).toRingHom =
      Ideal.span {(X ^ n - 1 : R[X])} := by
    ext f
    rw [Ideal.mem_span_singleton, ← AdjoinRoot.mk_eq_zero]
    exact map_eq_zero_iff e e.injective
  rw [SchemeAction.orbit_def, rootsOfUnityAction, orbitMap_scaling_one, toLine_left, h]
  -- The map of spaces underlying `Spec.map φ` is `PrimeSpectrum.comap φ`.
  refine (range_comap_of_surjective _ _ (e.surjective.comp AdjoinRoot.mk_surjective)).trans ?_
  exact (congrArg (fun I : Ideal R[X] ↦ PrimeSpectrum.zeroLocus (I : Set R[X])) hker).trans
    (PrimeSpectrum.zeroLocus_span _)

/-- The orbit of `1` under `μₙ` is closed in the affine line. -/
theorem isClosed_orbit_one : IsClosed (SchemeAction.orbit μ[n, R] (1 : 𝟙_ _ ⟶ 𝐒[R, R[X]])) :=
  orbit_one_eq_zeroLocus R n ▸ PrimeSpectrum.isClosed_zeroLocus _

/-- For a homomorphism `R → R'`, the preimage in the line over `R'` of the orbit of `1` under `μₙ`
is the orbit of `1` over `R'`. -/
theorem preimage_orbit_one {R' : Type u} [CommRing R'] (φ : R →+* R') :
    Spec.map (CommRingCat.ofHom (mapRingHom φ)) ⁻¹'
        SchemeAction.orbit μ[n, R] (1 : 𝟙_ _ ⟶ 𝐒[R, R[X]]) =
      SchemeAction.orbit μ[n, R'] (1 : 𝟙_ _ ⟶ 𝐒[R', R'[X]]) := by
  rw [orbit_one_eq_zeroLocus, orbit_one_eq_zeroLocus]
  -- The map of spaces underlying `Spec.map φ` is `PrimeSpectrum.comap φ`.
  exact (PrimeSpectrum.preimage_comap_zeroLocus (mapRingHom φ) _).trans (by simp)

/-- Over a field with a primitive `n`-th root of unity, the orbit of `1` under `μₙ` consists of the
points `X = ζ` for the `n`-th roots of unity `ζ`. -/
theorem mem_orbit_one_iff {k : Type u} [Field k] {n : ℕ} [NeZero n] {ω : k}
    (hω : IsPrimitiveRoot ω n) (p : PrimeSpectrum k[X]) :
    p ∈ SchemeAction.orbit μ[n, k] (1 : 𝟙_ _ ⟶ 𝐒[k, k[X]]) ↔
      ∃ ζ : k, ζ ^ n = 1 ∧ p.asIdeal = Ideal.span {X - C ζ} := by
  rw [orbit_one_eq_zeroLocus]
  refine (PrimeSpectrum.mem_zeroLocus p _).trans (Set.singleton_subset_iff.trans ?_)
  rw [X_pow_sub_one_eq_prod (NeZero.pos n) hω, SetLike.mem_coe, p.isPrime.prod_mem_iff]
  simp only [mem_nthRootsFinset (NeZero.pos n),
    PrincipalIdealRing.mem_iff_eq_span_singleton_of_irreducible (irreducible_X_sub_C _)
      p.isPrime.ne_top]

end RootsOfUnity

/-! ### Cube roots of unity over `ℝ` and `ℂ` -/

private theorem irreducible_X_sq_add_X_add_one : Irreducible (X ^ 2 + X + 1 : ℝ[X]) := by
  have hd : (X ^ 2 + X + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp [hd]) fun x hx ↦ ?_
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
  nlinarith [sq_nonneg (x + 1 / 2)]

/-- **Over `ℝ` the orbit of `1` under `μ₃` consists of the closed points `(X - 1)` and
`(X² + X + 1)`** of the affine line. -/
theorem mem_orbit_one_real_iff (p : PrimeSpectrum ℝ[X]) :
    p ∈ SchemeAction.orbit μ[3, ℝ] (1 : 𝟙_ _ ⟶ 𝐒[ℝ, ℝ[X]]) ↔
      p.asIdeal = Ideal.span {X - C 1} ∨ p.asIdeal = Ideal.span {X ^ 2 + X + 1} := by
  have h : (X ^ 3 - 1 : ℝ[X]) = (X - C 1) * (X ^ 2 + X + 1) := by simp only [map_one]; ring
  rw [orbit_one_eq_zeroLocus]
  refine (PrimeSpectrum.mem_zeroLocus p _).trans (Set.singleton_subset_iff.trans ?_)
  rw [h, SetLike.mem_coe, p.isPrime.mul_mem_iff_mem_or_mem,
    PrincipalIdealRing.mem_iff_eq_span_singleton_of_irreducible (irreducible_X_sub_C 1)
      p.isPrime.ne_top,
    PrincipalIdealRing.mem_iff_eq_span_singleton_of_irreducible irreducible_X_sq_add_X_add_one
      p.isPrime.ne_top]

/-- Over `ℝ` the orbit of `1` under `μ₃` has exactly two points. -/
theorem ncard_orbit_one_real :
    (SchemeAction.orbit μ[3, ℝ] (1 : 𝟙_ _ ⟶ 𝐒[ℝ, ℝ[X]])).ncard = 2 := by
  let P : PrimeSpectrum ℝ[X] := ⟨_, (PrincipalIdealRing.isMaximal_of_irreducible
    (irreducible_X_sub_C (1 : ℝ))).isPrime⟩
  let Q : PrimeSpectrum ℝ[X] :=
    ⟨_, (PrincipalIdealRing.isMaximal_of_irreducible irreducible_X_sq_add_X_add_one).isPrime⟩
  -- The polynomial `X² + X + 1` takes the value `3` at `1`, so it vanishes at `Q` but not at `P`.
  have hPQ : P ≠ Q := fun h ↦ by
    have : X ^ 2 + X + 1 ∈ P.asIdeal := h ▸ Ideal.mem_span_singleton_self _
    have := dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp this)
    norm_num [IsRoot] at this
  rw [← Set.ncard_pair hPQ]
  exact congrArg Set.ncard (Set.ext fun p ↦ (mem_orbit_one_real_iff p).trans
    (or_congr (PrimeSpectrum.ext_iff (y := P)).symm (PrimeSpectrum.ext_iff (y := Q)).symm))

/-- The group scheme `μ₃` has exactly one real point. -/
theorem card_sections_real : Nat.card (𝟙_ (Over (Spec (.of ℝ))) ⟶ μ[3, ℝ]) = 1 := by
  rw [Nat.card_congr (sectionsMulEquiv ℝ 3).toEquiv, Nat.card_eq_one_iff_exists]
  refine ⟨1, fun ζ ↦ Subtype.ext (Units.ext ?_)⟩
  have h : ((ζ : ℝˣ) : ℝ) ^ 3 = 1 ^ 3 := by
    rw [one_pow, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 3 _).mp ζ.property, Units.val_one]
  exact (by decide : Odd 3).pow_injective h

/-- **The preimage in the complex line of the orbit of `1` under `μ₃` over `ℝ`** consists of the
points `X = ζ` for the complex cube roots of unity `ζ`. -/
theorem mem_preimage_orbit_one_real_iff (p : PrimeSpectrum ℂ[X]) :
    p ∈ Spec.map (CommRingCat.ofHom (mapRingHom Complex.ofRealHom)) ⁻¹'
        SchemeAction.orbit μ[3, ℝ] (1 : 𝟙_ _ ⟶ 𝐒[ℝ, ℝ[X]]) ↔
      ∃ ζ : ℂ, ζ ^ 3 = 1 ∧ p.asIdeal = Ideal.span {X - C ζ} := by
  rw [preimage_orbit_one]
  exact mem_orbit_one_iff (Complex.isPrimitiveRoot_exp 3 three_ne_zero) p

/-- The preimage in the complex line of the orbit of `1` under `μ₃` over `ℝ` is the orbit of `1`
under the group of complex points of `μ₃`: the union of the translates of `1` by these points. -/
theorem preimage_orbit_one_real_eq_iUnion :
    Spec.map (CommRingCat.ofHom (mapRingHom Complex.ofRealHom)) ⁻¹'
        SchemeAction.orbit μ[3, ℝ] (1 : 𝟙_ _ ⟶ 𝐒[ℝ, ℝ[X]]) =
      ⋃ g : 𝟙_ (Over (Spec (.of ℂ))) ⟶ μ[3, ℂ],
        Set.range (g • (1 : 𝟙_ _ ⟶ 𝐒[ℂ, ℂ[X]])).left := by
  rw [preimage_orbit_one, ← SchemeAction.orbit_inter_closedPoints]
  refine (Set.inter_eq_left.mpr fun p hp ↦ ?_).symm
  obtain ⟨ζ, -, hζ⟩ := (mem_orbit_one_iff (Complex.isPrimitiveRoot_exp 3 three_ne_zero) p).mp hp
  refine mem_closedPoints_iff.mpr ((PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr ?_)
  exact hζ ▸ PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C ζ)

/-- The group scheme `μ₃` has exactly three complex points. -/
theorem card_sections_complex : Nat.card (𝟙_ (Over (Spec (.of ℂ))) ⟶ μ[3, ℂ]) = 3 := by
  rw [Nat.card_congr (sectionsMulEquiv ℂ 3).toEquiv, Complex.card_rootsOfUnity]

end

end TauCeti.Examples.Scaling
