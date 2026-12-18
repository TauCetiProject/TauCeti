/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Triangle.Group
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal

/-!
# Filling the cusp of the modular triangle

In the marking of `TauCeti.ModularGroup.triangleGroupEquiv`, the peripheral generator
`z` goes to the inverse translation. Imposing the relation `T ^ N = 1` replaces the cusp by
a cone point of order `N` for `N > 6`. The resulting epimorphism kills exactly the normal
closure of that power. It therefore preserves the quotient by the projective principal
congruence subgroup. Interpreting this abstract quotient as the deck group at prime level
requires identifying the geometric cover with the compact modular curve cover.

We work with the abstract triangle group so that the map can be used with any marked
geometric realization. The reduction target at composite level is the signed quotient,
since the center of the special linear group can be larger than the signs.

## References

* Benjamin Bakker and Jacob Tsimerman, *p-torsion monodromy representations of elliptic
  curves over geometric function fields*, Annals of Mathematics 184 (2016), §3, pp. 717–719.
-/

public section

noncomputable section

open scoped MatrixGroups
open _root_.ModularGroup

namespace TauCeti

namespace ModularGroup

open TriangleGroup TauCeti.CongruenceSubgroup

variable (N : ℕ)

/-- The cusp-filling homomorphism from the modular group to `Δ(3, 2, N)`.
The marking sends `S T` to `x`, `S` to `y` and `T⁻¹` to `z`. -/
def cuspFilling : PSL(2, ℤ) →* TriangleGroup 3 2 N :=
  (TriangleGroup.lift (x 3 2 N) (y 3 2 N) (z 3 2 N) (x_pow ..) (y_pow ..)
    (pow_zero _) (z_mul_y_mul_x ..)).comp triangleGroupEquiv.symm.toMonoidHom

@[simp]
theorem cuspFilling_coe_R : cuspFilling N (R : PSL(2, ℤ)) = x 3 2 N := by
  simp [cuspFilling]

@[simp]
theorem cuspFilling_coe_S : cuspFilling N (S : PSL(2, ℤ)) = y 3 2 N := by
  simp [cuspFilling]

@[simp]
theorem cuspFilling_coe_T : cuspFilling N (T : PSL(2, ℤ)) = (z 3 2 N)⁻¹ := by
  rw [← inv_inj, ← map_inv, ← triangleGroupEquiv_z]
  simp [cuspFilling, -triangleGroupEquiv_z]

/-- Every element of the filled triangle group has an integral modular representative. -/
theorem cuspFilling_surjective : Function.Surjective (cuspFilling N) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← closure_x_y 3 2 N]
  exact (Subgroup.closure_le _).mpr (Set.insert_subset
    ⟨_, cuspFilling_coe_R N⟩ (Set.singleton_subset_iff.mpr ⟨_, cuspFilling_coe_S N⟩))

private theorem ker_cuspFilling_le_of_pow_eq_one {G : Type*} [Group G] (f : PSL(2, ℤ) →* G)
    (h : f (T : PSL(2, ℤ)) ^ N = 1) : (cuspFilling N).ker ≤ f.ker := by
  let g := f.comp triangleGroupEquiv.toMonoidHom
  let F : TriangleGroup 3 2 N →* G := TriangleGroup.lift
    (g (x 3 2 0)) (g (y 3 2 0)) (g (z 3 2 0))
    (by rw [← map_pow, x_pow, map_one]) (by rw [← map_pow, y_pow, map_one])
    (by simp [g, inv_pow, h]) (by rw [← map_mul, ← map_mul, z_mul_y_mul_x, map_one])
  have he : (F.comp (cuspFilling N)).comp triangleGroupEquiv.toMonoidHom = g := by
    apply TriangleGroup.hom_ext <;> simp [F, g, coe_S_mul_coe_T]
  intro a ha
  have ha' := DFunLike.congr_fun he (triangleGroupEquiv.symm a)
  simpa [g, MonoidHom.mem_ker.mp ha] using ha'.symm

/-- Filling kills exactly the normal closure of the peripheral power. -/
theorem ker_cuspFilling :
    (cuspFilling N).ker = Subgroup.normalClosure {(T : PSL(2, ℤ)) ^ N} := by
  apply le_antisymm
  · let K := Subgroup.normalClosure {(T : PSL(2, ℤ)) ^ N}
    have h := ker_cuspFilling_le_of_pow_eq_one N (QuotientGroup.mk' K) (by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure rfl)
    rwa [QuotientGroup.ker_mk'] at h
  · exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr
      (by simp [MonoidHom.mem_ker, inv_pow]))

/-- The kernel of a modular representation contains the filling kernel exactly when
`f(T)^N = 1`. At level zero this condition is automatic and the cusp remains. -/
theorem ker_cuspFilling_le_iff {G : Type*} [Monoid G] (f : PSL(2, ℤ) →* G) :
    (cuspFilling N).ker ≤ f.ker ↔ f (T : PSL(2, ℤ)) ^ N = 1 := by
  rw [ker_cuspFilling, ← Subgroup.normalClosure_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, MonoidHom.mem_ker, map_pow]

namespace cuspFilling

variable {N} {G : Type*} [Monoid G] (f : PSL(2, ℤ) →* G) (hf : f (T : PSL(2, ℤ)) ^ N = 1)

/-- Descend a modular representation killing the peripheral power to `Δ(3, 2, N)`. -/
def lift : TriangleGroup 3 2 N →* G :=
  (QuotientGroup.lift _ f ((ker_cuspFilling_le_iff N f).mpr hf)).comp
    (QuotientGroup.liftEquiv _ (cuspFilling_surjective N) rfl).symm.toMonoidHom

@[simp]
theorem lift_cuspFilling_apply (g : PSL(2, ℤ)) :
    lift f hf (cuspFilling N g) = f g := by
  rw [lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← QuotientGroup.liftEquiv_mk _ (cuspFilling_surjective N) rfl g,
    MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']

@[simp]
theorem lift_comp_cuspFilling : (lift f hf).comp (cuspFilling N) = f :=
  MonoidHom.ext (lift_cuspFilling_apply f hf)

theorem lift_unique (F : TriangleGroup 3 2 N →* G) (hF : F.comp (cuspFilling N) = f) :
    F = lift f hf :=
  (MonoidHom.cancel_right (cuspFilling_surjective N)).mp
    (hF.trans (lift_comp_cuspFilling f hf).symm)

end cuspFilling

/-- A modular representation descends uniquely through filling exactly when it kills
the peripheral power. -/
theorem existsUnique_comp_cuspFilling_iff {G : Type*} [Monoid G] (f : PSL(2, ℤ) →* G) :
    (∃! F : TriangleGroup 3 2 N →* G, F.comp (cuspFilling N) = f) ↔
      f (T : PSL(2, ℤ)) ^ N = 1 := by
  constructor
  · rintro ⟨F, rfl, -⟩
    rw [← ker_cuspFilling_le_iff]
    intro g hg
    simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hg]
  · intro hf
    exact ⟨cuspFilling.lift f hf, cuspFilling.lift_comp_cuspFilling f hf,
      cuspFilling.lift_unique f hf⟩

/-- The filling kernel lies in principal level, so reduction survives cusp filling. -/
theorem ker_cuspFilling_le_GammaProjective :
    (cuspFilling N).ker ≤ GammaProjective N := by
  rw [ker_cuspFilling, ← Subgroup.normalClosure_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, coe_T_pow_mem_GammaProjective_iff]

/-- An integral lift detects membership in the filled principal subgroup. -/
@[simp high] -- Apply before Subgroup.mem_map expands membership into an existential.
theorem cuspFilling_mem_map_GammaProjective_iff (g : PSL(2, ℤ)) :
    cuspFilling N g ∈ (GammaProjective N).map (cuspFilling N) ↔ g ∈ GammaProjective N := by
  rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self (ker_cuspFilling_le_GammaProjective N)]

/-- The peripheral generator `z` has exact order `N` for positive `N` and infinite order
at level zero. -/
@[simp]
theorem _root_.TauCeti.TriangleGroup.orderOf_z_three_two : orderOf (z 3 2 N) = N := by
  refine Nat.dvd_antisymm (orderOf_z_dvd ..) ?_
  rw [← coe_T_pow_mem_GammaProjective_iff]
  apply ker_cuspFilling_le_GammaProjective
  rw [MonoidHom.mem_ker, map_pow, cuspFilling_coe_T, inv_pow, pow_orderOf_eq_one, inv_one]

/-- The image of principal level under filling is normal in the abstract triangle group
`Δ(3, 2, N)`. -/
instance normal_map_cuspFilling :
    ((GammaProjective N).map (cuspFilling N)).Normal :=
  (GammaProjective_normal N).map _ (cuspFilling_surjective N)

/-- The group quotient by the filled principal subgroup is canonically the same as
the original projective principal quotient. -/
def quotientCuspFillingEquiv :
    PSL(2, ℤ) ⧸ GammaProjective N ≃*
      TriangleGroup 3 2 N ⧸ (GammaProjective N).map (cuspFilling N) :=
  QuotientGroup.liftEquiv (GammaProjective N)
    (φ := (QuotientGroup.mk' _).comp (cuspFilling N))
    ((QuotientGroup.mk'_surjective _).comp (cuspFilling_surjective N)) (by
      rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk',
        Subgroup.comap_map_eq_self (ker_cuspFilling_le_GammaProjective N)])

@[simp]
theorem quotientCuspFillingEquiv_mk (g : PSL(2, ℤ)) :
    quotientCuspFillingEquiv N (QuotientGroup.mk g) = QuotientGroup.mk (cuspFilling N g) :=
  QuotientGroup.liftEquiv_mk _ _ _ g

/-- Whenever `ZMod N` has no zero divisors (in particular at prime level), the quotient
by the filled principal subgroup is `PSL(2, ZMod N)`. -/
def quotientCuspFillingEquivPSL [NoZeroDivisors (ZMod N)] :
    TriangleGroup 3 2 N ⧸ (GammaProjective N).map (cuspFilling N) ≃* PSL(2, ZMod N) :=
  (quotientCuspFillingEquiv N).symm.trans
    ((quotientGammaProjectiveEquiv N).trans (Matrix.SignedQuotient.equivPSL (ZMod N)))

/-- The equivalence sends the class of an integral lift to its entrywise reduction modulo `N`. -/
@[simp]
theorem quotientCuspFillingEquivPSL_mk [NoZeroDivisors (ZMod N)] (A : SL(2, ℤ)) :
    quotientCuspFillingEquivPSL N (QuotientGroup.mk (cuspFilling N A)) =
      QuotientGroup.mk (_root_.Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A) := by
  rw [← quotientCuspFillingEquiv_mk]
  simp [quotientCuspFillingEquivPSL, -quotientCuspFillingEquiv_mk]

open TriangleOrder UpperHalfPlane.ConvexPolygon
open scoped _root_.Real

/-- A cofinite realization of cusp filling with its marked vertex transformations.
In particular the image of the positive translation is the inverse rotation at vertex two. -/
theorem exists_cuspFilling_triangleGroup (hN : 6 < N) :
    ∃ P : UpperHalfPlane.ConvexPolygon 3, P.interiorAngle 0 = π / 3 ∧
      P.interiorAngle 1 = π / 2 ∧ P.interiorAngle 2 = π / N ∧ P.triangleGroup.IsCofinite ∧
      ∃ e : TriangleGroup 3 2 N ≃* P.triangleGroup,
        (e (cuspFilling N R) : PSL(2, ℝ)) = P.vertexReflectionComp 0 ∧
        (e (cuspFilling N S) : PSL(2, ℝ)) = P.vertexReflectionComp 1 ∧
        (e (cuspFilling N T) : PSL(2, ℝ)) = (P.vertexReflectionComp 2)⁻¹ := by
  have hh := (isHyperbolic_three_two_iff N (by omega)).mpr hN
  obtain ⟨P, h₀, h₁, h₂, hc, _⟩ := hh.exists_isCofinite_triangleGroup
  -- Transport the marked presentation along the three order equalities together.
  have marked {a b c : TriangleOrder} (ha : P.interiorAngle 0 = a.angle)
      (hb : P.interiorAngle 1 = b.angle) (hc : P.interiorAngle 2 = c.angle) :
      ∃ e : TriangleGroup a.order b.order c.order ≃* P.triangleGroup,
        (e (x _ _ _) : PSL(2, ℝ)) = P.vertexReflectionComp 0 ∧
        (e (y _ _ _) : PSL(2, ℝ)) = P.vertexReflectionComp 1 ∧
        (e (z _ _ _) : PSL(2, ℝ)) = P.vertexReflectionComp 2 :=
    ⟨UpperHalfPlane.ConvexPolygon.triangleGroupEquiv ha hb hc, coe_triangleGroupEquiv_x ha hb hc,
      coe_triangleGroupEquiv_y ha hb hc, coe_triangleGroupEquiv_z ha hb hc⟩
  have he := marked h₀ h₁ h₂
  rw [order_elliptic, order_elliptic, order_elliptic] at he
  obtain ⟨e, hx, hy, hz⟩ := he
  simp only [angle_elliptic, Nat.cast_ofNat] at h₀ h₁ h₂
  refine ⟨P, h₀, h₁, h₂, hc, e, ?_⟩
  simp only [cuspFilling_coe_R, cuspFilling_coe_S, cuspFilling_coe_T, map_inv,
    Subgroup.coe_inv, hx, hy, hz, and_self]

end ModularGroup

end TauCeti
