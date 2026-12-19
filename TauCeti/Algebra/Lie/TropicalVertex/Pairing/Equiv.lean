/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Composition

/-!
# Tropical pairings from coordinate isomorphisms

Compatible additive isomorphisms of degrees and tangent vectors give a tropical pairing whose
character map precomposes with the inverse tangent isomorphism. The positive degree functions
may differ; the cutoff modulus is the canonical finite maximum supplied by
`PositiveDegreeMap.ofAddEquiv`.

When the degree isomorphism carries the source allowed monoid onto the target allowed monoid,
the forward and reverse pairings induce inverse Lie homomorphisms and inverse homomorphisms of
completed BCH groups on the full character submodules, even though their cutoff moduli need not
be inverse functions.

Adapted from [Mei](https://github.com/yuma-mizuno-lean/Mei),
`Mei/Algebra/Lie/Logarithmic/Pairing/Equiv.lean` at commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0).
Original notice: Copyright (c) 2026 Mei contributors. All rights reserved. Authors: Codex.

## References

* M. Gross and B. Siebert, *From real affine geometry to complex geometry*,
  Ann. of Math. 174 (2011), arXiv:0712.2387v2.
* M. Gross, R. Pandharipande, and B. Siebert, *The tropical vertex*,
  Duke Math. J. 153 (2010), arXiv:0902.0779.
* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  Example 2.1(ii), arXiv:1503.06183v5.
-/

public section

noncomputable section

namespace TauCeti.TropicalPairing

open TropicalVertex

section Pairing

variable {R Γ Γ' Λ Λ' : Type*} [CommSemiring R]
  [AddCommMonoid Γ] [AddCommMonoid Γ'] [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}
  (T : Γ ≃+ Γ') (S : Λ ≃+ Λ') (hP : d.monoid.map T ≤ e.monoid)
  (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) (U : Submodule R (Λ →+ R))

/-- Compatible additive isomorphisms of degrees and tangent vectors give a tropical pairing whose
character map is the inverse dual of the tangent isomorphism. -/
def ofEquiv : TropicalPairing d e ρ ρ' U :=
  ofSpatialEquiv (PositiveDegreeMap.ofAddEquiv T hP) S
    (fun n hn ↦ by simpa only [PositiveDegreeMap.ofAddEquiv_apply] using hρ n hn) U

/-- The degree map is the canonical finite-cutoff comparison of the coordinate isomorphism. -/
@[simp]
theorem ofEquiv_degreeMap :
    (ofEquiv T S hP hρ U).degreeMap = PositiveDegreeMap.ofAddEquiv T hP :=
  ofSpatialEquiv_degreeMap _ _ _ U

/-- Characters transform contravariantly by the inverse tangent isomorphism. -/
@[simp]
theorem ofEquiv_characterMap (m : U) :
    (ofEquiv T S hP hρ U).characterMap m = m.val.comp S.symm.toAddMonoidHom := by
  ext v
  exact ofSpatialEquiv_characterMap_apply _ _ _ m v

/-- The canonical cutoff is the least bound on source degrees surviving a target order. -/
theorem ofEquiv_modulus_le_iff (k l : ℕ) :
    (ofEquiv T S hP hρ U).degreeMap.modulus k ≤ l ↔
      ∀ n ∈ d.monoid, e.degree (T n) ≤ k → d.degree n ≤ l := by
  rw [ofEquiv_degreeMap]
  exact PositiveDegreeMap.ofAddEquiv_modulus_le_iff T hP k l

end Pairing

section IdentityProjection

variable {R Γ Γ' : Type*} [CommSemiring R] [AddCommMonoid Γ] [AddCommMonoid Γ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'}
  (T : Γ ≃+ Γ') (hP : d.monoid.map T ≤ e.monoid) (U : Submodule R (Γ →+ R))

/-- For identity spatial projections, an additive isomorphism carrying the source allowed monoid
into the target allowed monoid gives a tropical pairing with its inverse dual. -/
def ofAddEquiv : TropicalPairing d e (AddMonoidHom.id Γ) (AddMonoidHom.id Γ') U :=
  ofEquiv T T hP (fun _ _ ↦ rfl) U

/-- The degree map of `ofAddEquiv` is `PositiveDegreeMap.ofAddEquiv`. -/
@[simp]
theorem ofAddEquiv_degreeMap :
    (ofAddEquiv T hP U).degreeMap = PositiveDegreeMap.ofAddEquiv T hP :=
  ofEquiv_degreeMap T T hP (fun _ _ ↦ rfl) U

/-- Characters transform by precomposition with the inverse isomorphism. -/
@[simp]
theorem ofAddEquiv_characterMap (m : U) :
    (ofAddEquiv T hP U).characterMap m = m.val.comp T.symm.toAddMonoidHom :=
  ofEquiv_characterMap T T hP (fun _ _ ↦ rfl) U m

/-- The cutoff modulus of `ofAddEquiv` is the maximum source degree at bounded target degree. -/
theorem ofAddEquiv_modulus_le_iff (k l : ℕ) :
    (ofAddEquiv T hP U).degreeMap.modulus k ≤ l ↔
      ∀ n ∈ d.monoid, e.degree (T n) ≤ k → d.degree n ≤ l := by
  rw [ofAddEquiv_degreeMap]
  exact PositiveDegreeMap.ofAddEquiv_modulus_le_iff T hP k l

end IdentityProjection

section Inverse

variable {R Γ Γ' Λ Λ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ']
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

/-- Reversing an additive isomorphism that maps `d.monoid` onto `e.monoid` maps `e.monoid` onto
`d.monoid`. -/
theorem map_symm_monoid_of_map_eq (T : Γ ≃+ Γ') (hP : d.monoid.map T = e.monoid) :
    e.monoid.map T.symm = d.monoid := by
  ext n
  constructor
  · rintro ⟨n', hn', rfl⟩
    rw [← hP] at hn'
    obtain ⟨m, hm, rfl⟩ := hn'
    rw [T.symm_apply_apply]
    exact hm
  · intro hn
    refine ⟨T n, ?_, T.symm_apply_apply n⟩
    rw [← hP]
    exact AddSubmonoid.mem_map_of_mem T hn

/-- Reversing compatible coordinate isomorphisms preserves the intertwining relation on the target
allowed monoid. -/
theorem symm_comm_of_map_eq (T : Γ ≃+ Γ') (S : Λ ≃+ Λ') (hP : d.monoid.map T = e.monoid)
    (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n)) :
    ∀ n' ∈ e.monoid, ρ (T.symm n') = S.symm (ρ' n') := by
  intro n' hn'
  have hm : T.symm n' ∈ d.monoid := by
    rw [← map_symm_monoid_of_map_eq T hP]
    exact AddSubmonoid.mem_map_of_mem T.symm hn'
  apply S.injective
  rw [S.apply_symm_apply, ← hρ (T.symm n') hm, T.apply_symm_apply]

variable [CommRing R] (T : Γ ≃+ Γ') (S : Λ ≃+ Λ')
  (hP : d.monoid.map T = e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))

/-- The reverse coordinate pairing is a left inverse on the full character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
@[simp]
theorem ofEquiv_restrictGradedLieHom_symm_comp [DecidableEq Γ] [DecidableEq Γ'] :
    ((ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
        (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
          (fun _ ↦ Submodule.mem_top)).toLieHom.comp
      ((ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top)).toLieHom = LieHom.id := by
  apply LieHom.ext
  intro x
  induction x using characterSubalgebra_induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | single n m =>
    rw [LieHom.comp_apply, GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom,
      restrictGradedLieHom_restrictedSingle, restrictGradedLieHom_restrictedSingle, LieHom.id_apply]
    apply Subtype.ext
    rw [coe_restrictedSingle, coe_restrictedSingle]
    refine single_congr d ρ (by simp) ?_
    ext v
    simp

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the full character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ ⊤ ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' ⊤ :=
  { ((ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
      (fun _ ↦ Submodule.mem_top)).toLieHom with
    invFun := (ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
      (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top)
    left_inv := fun x ↦ LieHom.congr_fun (ofEquiv_restrictGradedLieHom_symm_comp T S hP hρ) x
    right_inv := fun y ↦ LieHom.congr_fun
      (ofEquiv_restrictGradedLieHom_symm_comp T.symm S.symm (map_symm_monoid_of_map_eq T hP)
        (symm_comm_of_map_eq T S hP hρ)) y }

/-- The forward Lie isomorphism is the restricted graded Lie homomorphism of `ofEquiv`. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ ⊤) :
    lieEquivOfEquiv T S hP hρ x =
      (ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top) x := (rfl)

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' ⊤) :
    (lieEquivOfEquiv T S hP hρ).symm y =
      (ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
        (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
          (fun _ ↦ Submodule.mem_top) y := (rfl)

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- Forward and reverse coordinate maps are inverse after completion, even for different degree
functions and noninverse cutoff moduli. -/
@[simp]
theorem ofEquiv_completedMap_symm_comp :
    ((ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
        (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
          (fun _ ↦ Submodule.mem_top)).completedMap.comp
      ((ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top)).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤)) := by
  rw [← GradedLieHom.completedMap_comp]
  refine (GradedLieHom.completedMap_congr _
    (GradedLieHom.id (restrictedGrading (R := R) d ρ ⊤)) fun x ↦ ?_).trans
      GradedLieHom.completedMap_id
  simpa only [GradedLieHom.coe_toLieHom, GradedLieHom.comp_apply, GradedLieHom.id_apply,
    LieHom.comp_apply, LieHom.id_apply] using
    LieHom.congr_fun (ofEquiv_restrictGradedLieHom_symm_comp T S hP hρ) x

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on the full character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' ⊤) :=
  ((ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
    (fun _ ↦ Submodule.mem_top)).completedMap.toMulEquiv
    ((ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
      (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top)).completedMap
    (ofEquiv_completedMap_symm_comp T S hP hρ)
    (ofEquiv_completedMap_symm_comp T.symm S.symm (map_symm_monoid_of_map_eq T hP)
      (symm_comm_of_map_eq T S hP hρ))

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤)) :
    completedEquivOfEquiv T S hP hρ g =
      ((ofEquiv T S hP.le hρ (⊤ : Submodule R (Λ →+ R))).restrictGradedLieHom
        (fun _ ↦ Submodule.mem_top)).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' ⊤)) :
    (completedEquivOfEquiv T S hP hρ).symm g =
      ((ofEquiv T.symm S.symm (map_symm_monoid_of_map_eq T hP).le
        (symm_comm_of_map_eq T S hP hρ) (⊤ : Submodule R (Λ' →+ R))).restrictGradedLieHom
          (fun _ ↦ Submodule.mem_top)).completedMap g := (rfl)

end Inverse

end TauCeti.TropicalPairing
