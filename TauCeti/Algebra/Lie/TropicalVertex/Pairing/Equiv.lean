/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.TropicalVertex.Pairing.Composition
public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Group.Submonoid.Operations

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

end IdentityProjection

section Inverse

variable {R Γ Γ' Λ Λ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ']
  [AddCommMonoid Λ] [AddCommMonoid Λ']
  {d : PositiveDegrees Γ} {e : PositiveDegrees Γ'} {ρ : Γ →+ Λ} {ρ' : Γ' →+ Λ'}

variable [CommRing R] (T : Γ ≃+ Γ') (S : Λ ≃+ Λ')

section Forward

variable (hP : d.monoid.map T ≤ e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))

/-- The graded Lie homomorphism in the forward coordinates, on all characters. -/
def ofEquivGradedLieHom [DecidableEq Γ] :
    GradedLieHom (ofEquiv T S hP hρ (⊤ : Submodule R (Λ →+ R))).degreeMap
      (restrictedGrading (R := R) d ρ ⊤) (restrictedGrading (R := R) e ρ' ⊤) :=
  (ofEquiv T S hP hρ (⊤ : Submodule R (Λ →+ R))).codRestrictGradedLieHom
    (fun _ ↦ Submodule.mem_top)

/-- The forward map forgets to the graded map of the coordinate pairing. -/
@[simp] theorem coe_ofEquivGradedLieHom [DecidableEq Γ]
    (x : characterSubalgebra d ρ (⊤ : Submodule R (Λ →+ R))) :
    (ofEquivGradedLieHom T S hP hρ x).val =
      (ofEquiv T S hP hρ (⊤ : Submodule R (Λ →+ R))).gradedLieHom x := by
  rw [ofEquivGradedLieHom, coe_codRestrictGradedLieHom]

/-- Forward coordinates transport a restricted single field to the image degree. -/
@[simp] theorem ofEquivGradedLieHom_restrictedSingle [DecidableEq Γ] (n : Γ)
    (m : restrictedCharacters d ρ (⊤ : Submodule R (Λ →+ R)) n) :
    ofEquivGradedLieHom T S hP hρ (restrictedSingle d ρ ⊤ n m) =
      let p := ofEquiv T S hP hρ (⊤ : Submodule R (Λ →+ R))
      restrictedSingle e ρ' ⊤ (p.degreeMap n)
        ⟨p.mapCharacter n m, (mem_restrictedCharacters e ρ' ⊤).mpr Submodule.mem_top⟩ := by
  rw [ofEquivGradedLieHom, codRestrictGradedLieHom_restrictedSingle]

end Forward

variable (hP : d.monoid.map T = e.monoid) (hρ : ∀ n ∈ d.monoid, ρ' (T n) = S (ρ n))

/-- The reverse graded map uses the cutoff associated with the inverse coordinates. -/
def ofEquivSymmGradedLieHom [DecidableEq Γ'] :
    GradedLieHom (ofEquiv T.symm S.symm (T.map_symm_of_map_eq hP).le
      (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
        T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)
      (⊤ : Submodule R (Λ' →+ R))).degreeMap
      (restrictedGrading (R := R) e ρ' ⊤) (restrictedGrading (R := R) d ρ ⊤) :=
  ofEquivGradedLieHom T.symm S.symm (T.map_symm_of_map_eq hP).le
    (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
      T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)

/-- The reverse map forgets to the graded map of the inverse coordinate pairing. -/
@[simp] theorem coe_ofEquivSymmGradedLieHom [DecidableEq Γ']
    (x : characterSubalgebra e ρ' (⊤ : Submodule R (Λ' →+ R))) :
    (ofEquivSymmGradedLieHom T S hP hρ x).val =
      (ofEquiv T.symm S.symm (T.map_symm_of_map_eq hP).le
        (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
          T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)
        (⊤ : Submodule R (Λ' →+ R))).gradedLieHom x :=
  by rw [ofEquivSymmGradedLieHom, coe_ofEquivGradedLieHom]

/-- Reverse coordinates transport a restricted single field to the inverse image degree. -/
@[simp] theorem ofEquivSymmGradedLieHom_restrictedSingle [DecidableEq Γ'] (n : Γ')
    (m : restrictedCharacters e ρ' (⊤ : Submodule R (Λ' →+ R)) n) :
    ofEquivSymmGradedLieHom T S hP hρ (restrictedSingle e ρ' ⊤ n m) =
      let p := ofEquiv T.symm S.symm (T.map_symm_of_map_eq hP).le
        (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
          T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)
        (⊤ : Submodule R (Λ' →+ R))
      restrictedSingle d ρ ⊤ (p.degreeMap n)
        ⟨p.mapCharacter n m, (mem_restrictedCharacters d ρ ⊤).mpr Submodule.mem_top⟩ := by
  rw [ofEquivSymmGradedLieHom, ofEquivGradedLieHom_restrictedSingle]

/-- The reverse coordinate pairing is a left inverse on the full character-restricted Lie algebra.
Only the underlying Lie maps agree with the identity; cutoff moduli remain independent. -/
@[simp]
theorem ofEquivSymmGradedLieHom_comp_ofEquivGradedLieHom [DecidableEq Γ] [DecidableEq Γ'] :
    (ofEquivSymmGradedLieHom T S hP hρ (R := R)).toLieHom.comp
      (ofEquivGradedLieHom T S hP.le hρ (R := R)).toLieHom = LieHom.id := by
  unfold ofEquivSymmGradedLieHom ofEquivGradedLieHom
  rw [← codRestrictGradedLieHom_comp, ← codRestrictGradedLieHom_id]
  apply LieHom.ext
  intro x
  apply Subtype.ext
  rw [GradedLieHom.coe_toLieHom, GradedLieHom.coe_toLieHom, coe_codRestrictGradedLieHom,
    coe_codRestrictGradedLieHom]
  exact LieHom.congr_fun (gradedLieHom_toLieHom_congr _ _ (by intro n; simp)
    (by intro m; ext v; simp)) x

/-- Compatible coordinate isomorphisms carrying `d.monoid` onto `e.monoid` induce a Lie algebra
isomorphism on the full character-restricted tropical vertex Lie algebras. -/
def lieEquivOfEquiv [DecidableEq Γ] [DecidableEq Γ'] :
    characterSubalgebra (R := R) d ρ ⊤ ≃ₗ⁅R⁆ characterSubalgebra (R := R) e ρ' ⊤ :=
  { (ofEquivGradedLieHom T S hP.le hρ (R := R)).toLieHom with
    invFun := ofEquivSymmGradedLieHom T S hP hρ (R := R)
    left_inv := fun x ↦ LieHom.congr_fun
      (ofEquivSymmGradedLieHom_comp_ofEquivGradedLieHom T S hP hρ) x
    -- The reverse map for the inverse coordinates reduces to the original forward map.
    right_inv := fun y ↦ LieHom.congr_fun
      (ofEquivSymmGradedLieHom_comp_ofEquivGradedLieHom T.symm S.symm (T.map_symm_of_map_eq hP)
        (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
          T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ)) y }

/-- The forward Lie isomorphism is the restricted graded Lie homomorphism of `ofEquiv`. -/
@[simp]
theorem lieEquivOfEquiv_apply [DecidableEq Γ] [DecidableEq Γ']
    (x : characterSubalgebra (R := R) d ρ ⊤) :
    lieEquivOfEquiv T S hP hρ x =
      ofEquivGradedLieHom T S hP.le hρ (R := R) x := (rfl)

/-- The inverse Lie isomorphism is the restricted graded Lie homomorphism of the reverse
pairing. -/
@[simp]
theorem lieEquivOfEquiv_symm_apply [DecidableEq Γ] [DecidableEq Γ']
    (y : characterSubalgebra (R := R) e ρ' ⊤) :
    (lieEquivOfEquiv T S hP hρ).symm y =
      ofEquivSymmGradedLieHom T S hP hρ (R := R) y := (rfl)

open scoped TropicalVertex

variable [Algebra ℚ R] [DecidableEq Γ] [DecidableEq Γ']

/-- Forward and reverse coordinate maps are inverse after completion, even for different degree
functions and noninverse cutoff moduli. -/
@[simp]
theorem completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom :
    (ofEquivSymmGradedLieHom T S hP hρ (R := R)).completedMap.comp
      (ofEquivGradedLieHom T S hP.le hρ (R := R)).completedMap =
      MonoidHom.id (d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤)) := by
  rw [← GradedLieHom.completedMap_comp]
  exact (GradedLieHom.completedMap_congr_toLieHom _
    (GradedLieHom.id (restrictedGrading (R := R) d ρ ⊤))
      (by rw [GradedLieHom.toLieHom_comp, GradedLieHom.toLieHom_id,
        ofEquivSymmGradedLieHom_comp_ofEquivGradedLieHom])).trans
    GradedLieHom.completedMap_id

/-- Coordinate isomorphisms carrying `d.monoid` onto `e.monoid` identify the completed tropical
vertex groups on the full character submodules. -/
def completedEquivOfEquiv :
    d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤) ≃*
      e.completedBCHGroup (restrictedGrading (R := R) e ρ' ⊤) :=
  (ofEquivGradedLieHom T S hP.le hρ (R := R)).completedMap.toMulEquiv
    (ofEquivSymmGradedLieHom T S hP hρ (R := R)).completedMap
    (completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom T S hP hρ)
    -- Double inversion of both coordinate equivalences recovers the forward map.
    (completedMap_ofEquivSymmGradedLieHom_comp_completedMap_ofEquivGradedLieHom T.symm S.symm
      (T.map_symm_of_map_eq hP)
      (show ∀ n ∈ e.monoid, ρ (T.symm n) = S.symm (ρ' n) from
        T.apply_symm_eq_symm_apply_of_le_map S.toEquiv hP.ge hρ))

/-- The forward coordinate group isomorphism is the pairing's completed map. -/
@[simp]
theorem completedEquivOfEquiv_apply
    (g : d.completedBCHGroup (restrictedGrading (R := R) d ρ ⊤)) :
    completedEquivOfEquiv T S hP hρ g =
      (ofEquivGradedLieHom T S hP.le hρ (R := R)).completedMap g := (rfl)

/-- The inverse coordinate group isomorphism uses the reverse pairing and its own cutoff
modulus. -/
@[simp]
theorem completedEquivOfEquiv_symm_apply
    (g : e.completedBCHGroup (restrictedGrading (R := R) e ρ' ⊤)) :
    (completedEquivOfEquiv T S hP hρ).symm g =
      (ofEquivSymmGradedLieHom T S hP hρ (R := R)).completedMap g := (rfl)

end Inverse

end TauCeti.TropicalPairing
