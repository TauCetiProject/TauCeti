/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Glue
public import TauCeti.LowDimTopology.Bordered.Torus.Diagram
public import TauCeti.LowDimTopology.Heegaard.StableInvariant

/-!
# Gluing solid-torus diagrams into closed diagrams of genus two

Two solid tori glued along their boundaries give the three-sphere when the meridian of each meets
the meridian of the other once, and `S¹ × S²` when the two meridians are glued together. This file
carries out both gluings on bordered Heegaard diagrams by
`TauCeti.BorderedHeegaardRegionSystem.glue` and computes the hat homology of the resulting closed
diagrams of genus two. In both, the second piece is the solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.solidTorus`, with boundary `-Z` for the genus-one pointed
matched circle `Z`, and the first piece has boundary `Z`: it is the dual solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus` for the three-sphere, and the mirror
solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` for `S¹ × S²`.

**The boundaries.** In `dualSolidTorus` and in `mirrorSolidTorus` the arc `0` runs from the
point `1` to the point `3` and the arc `1` from the point `2` to the point `0`; in `solidTorus` the
arc `0` runs from the point `0` to the point `2` and the arc `1` from the point `3` to the point
`1`.
Reversing the boundary, the point `i` becomes `3 - i`, so each arc of `solidTorus` starts where the
arc with the same label ends, and ends where it starts
(`TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_dualSolidTorus_solidTorus`,
`TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_mirrorSolidTorus_solidTorus`). The glued
`α`-circle `a` is made of the two arcs `a`.

**The three-sphere.** The `β`-circle of `dualSolidTorus` crosses its arc `1` once, and that of
`solidTorus` its arc `0`. So each `β`-circle of the glued diagram
`TauCeti.BorderedHeegaardRegionSystem.glueDualSolidTorus` meets one `α`-circle in one point and
misses the other, a diagram of genus two of the three-sphere. The occupancies `{1}` and `{0}` of
the generators of the two pieces are complementary, so the pair of generators is a generator of the
glued diagram, and it is the only one
(`TauCeti.BorderedHeegaardIntersectionSystem.glueGeneratorEquiv`). The interval of the boundary
between the points `0` and `1` lies beside the left region `0` of `dualSolidTorus` and the right
region `1` of `solidTorus`, and the interval between the points `1` and `2` beside the right regions
of both; with the basepoint regions, this joins all four regions into one. So the glued diagram has
a single region, the complement of the four curves, which contains the basepoint. Its periodic
domains therefore vanish, it is weakly admissible, its hat differential vanishes for any Euler
characteristics of the region, and its hat homology has rank one, the rank of `\widehat{HF}(S³)`
(`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueDualSolidTorus`).

**`S¹ × S²`.** The `β`-circle of `mirrorSolidTorus` crosses its arc `0`, as does that of
`solidTorus`, so both `β`-circles of the glued diagram
`TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus` meet the `α`-circle `0` and miss the
`α`-circle `1`. The occupancies are both `{0}`, so the glued diagram has no generator, and its hat
homology vanishes (`TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorSolidTorus`),
while `\widehat{HF}(S¹ × S²)` has rank two. There is no contradiction: the regions `1` of the two
pieces meet the boundary in the same two intervals and glue to a nonnegative periodic domain, so
this diagram is not weakly admissible
(`TauCeti.BorderedHeegaardRegionSystem.not_weaklyAdmissible_glueMirrorSolidTorus`). Gluing a
provincially admissible piece to an admissible one gives a weakly admissible diagram
(`weaklyAdmissible_glue_of_provinciallyAdmissible_of_admissible` in the namespace
`TauCeti.BorderedHeegaardRegionSystem`), but neither piece is admissible: in each, the region `1`
is a nonnegative periodic domain
(`TauCeti.BorderedHeegaardRegionSystem.not_admissible_solidTorus`,
`TauCeti.BorderedHeegaardRegionSystem.not_admissible_mirrorSolidTorus`). The algebraic
counterpart is the bounded model of `δ¹ x = ρ₁₂ ⊗ x` needed for the pairing of rank two in
`TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

The same boundary data thus give closed diagrams with different hat homology, depending on the
meridian (`β`-circle) of the first solid-torus piece, that is, on its boundary parametrization. That
the incidence data come from actual surfaces of genus two, and that the diagrams present the
three-sphere and `S¹ × S²`, is geometric and not part of this file.

## Main definitions

* `TauCeti.BorderedHeegaardRegionSystem.glueDualSolidTorus`: the closed diagram obtained by gluing
  `dualSolidTorus` to `solidTorus`, of the three-sphere.
* `TauCeti.BorderedHeegaardRegionSystem.glueMirrorSolidTorus`: the closed diagram obtained by gluing
  `mirrorSolidTorus` to `solidTorus`, of `S¹ × S²`.

## Main results

* `TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_dualSolidTorus_solidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.isOppositeBoundary_mirrorSolidTorus_solidTorus`: the pieces
  have opposite boundaries.
* `TauCeti.BorderedHeegaardRegionSystem.occupied_glueLeft_solidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.natCard_generator_glue_solidTorus`: a generator of a
  diagram glued to `solidTorus` occupies the arc `1` of the other piece, and these generators
  are counted by those of the other piece occupying the arc `1`.
* `TauCeti.BorderedHeegaardRegionSystem.periodicDomains_glueDualSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.weaklyAdmissible_glueDualSolidTorus`: the diagram of the
  three-sphere has no nonzero periodic domain and is weakly admissible.
* `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueDualSolidTorus`: its hat homology
  has rank one.
* `TauCeti.BorderedHeegaardRegionSystem.not_weaklyAdmissible_glueMirrorSolidTorus`,
  `TauCeti.BorderedHeegaardRegionSystem.finrank_hatHomology_glueMirrorSolidTorus`: the diagram of
  `S¹ × S²` is not weakly admissible, and its hat homology vanishes.

## References

* R. Lipshitz, P. Ozsváth and D. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer. Math.
  Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), Section 4.1
  (gluing bordered Heegaard diagrams), Lemma 4.33 (admissibility of the glued diagram), Chapter 9
  (the pairing theorem) and Chapter 11 (solid tori).
-/

public section

noncomputable section

namespace TauCeti

namespace BorderedHeegaardRegionSystem

/-- **The dual solid torus and the solid torus have opposite boundaries**: each arc of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` starts at the reversed terminal end of the arc of
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus` with the same label, and ends at its reversed
initial end. -/
theorem isOppositeBoundary_dualSolidTorus_solidTorus :
    IsOppositeBoundary dualSolidTorus solidTorus := by
  refine isOppositeBoundary_iff.2 fun c ↦ ?_
  rw [solidTorus_arcEnd, dualSolidTorus_arcEnd]
  rcases c with a | a <;> fin_cases a <;> decide

/-- Every region of the dual solid-torus diagram lies beside its `β`-circle. -/
theorem isPointCovered_dualSolidTorus : dualSolidTorus.IsPointCovered :=
  isPointCovered_iff.2 fun r ↦ ⟨(), by fin_cases r <;> simp⟩

/-- Every region of the solid-torus diagram lies beside its `β`-circle. -/
theorem isPointCovered_solidTorus : solidTorus.IsPointCovered :=
  isPointCovered_iff.2 fun r ↦ ⟨(), by fin_cases r <;> simp⟩

section GlueSolidTorus

variable {g : ℕ} {AlphaCircle Point Region : Type*} [Fintype Point]
  {H : BorderedHeegaardRegionSystem g 4 (Fin 2) AlphaCircle Point Region}
  {e : (AlphaCircle ⊕ Empty) ⊕ Fin 2 ≃ Fin (g + 1)} {hopp : IsOppositeBoundary H solidTorus}
  {hH : H.IsPointCovered}

/-- **The occupancy of the left piece of a generator glued to `solidTorus`**: the generator of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` occupies the arc `0`, so the generator of the
piece glued to it occupies the arc `1`. -/
theorem occupied_glueLeft_solidTorus
    (x : (glue H solidTorus e hopp hH isPointCovered_solidTorus).Generator) :
    H.occupied (BorderedHeegaardIntersectionSystem.glueLeft e x) = {1} :=
  (congrArg (fun z ↦ H.occupied z.1)
    (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e x)).symm.trans
      ((BorderedHeegaardIntersectionSystem.glueGeneratorEquiv e x).property.trans
        (compl_occupied_solidTorus _))

/-- **A generator glued to `solidTorus` is determined by its left piece**: the generator of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` is unique. -/
theorem glueLeft_injective_solidTorus :
    Function.Injective (BorderedHeegaardIntersectionSystem.glueLeft e :
      (glue H solidTorus e hopp hH isPointCovered_solidTorus).Generator → H.Generator) :=
  fun x y h ↦ (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv e).injective (Subtype.ext
    ((BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e x).trans
      ((Prod.ext h (Subsingleton.elim _ _)).trans
        (BorderedHeegaardIntersectionSystem.coe_glueGeneratorEquiv e y).symm)))

/-- **The generators of a diagram glued to `solidTorus`** are counted by the generators of the
other piece occupying the arc `1`: the generator of
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` is unique and occupies the arc `0`. -/
theorem natCard_generator_glue_solidTorus :
    Nat.card (glue H solidTorus e hopp hH isPointCovered_solidTorus).Generator =
      Nat.card {y : H.Generator // H.occupied y = {1}} := by
  rw [glue_toHeegaardIntersectionSystem,
    Nat.card_congr (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv _),
    Nat.card_congr ((Equiv.prodUnique _ _).subtypeEquiv
      (q := fun y ↦ H.occupied y = {1}) fun y ↦ by
        rw [compl_occupied_solidTorus, Equiv.prodUnique_apply])]

end GlueSolidTorus

/-- **The closed diagram of genus two glued from two solid tori**: the dual solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.dualSolidTorus` glued to the solid-torus diagram
`TauCeti.BorderedHeegaardRegionSystem.solidTorus` along their boundaries, with the glued
`α`-circle `a` made of the two arcs `a`. Each of its `β`-circles meets one of its `α`-circles in a
single point and misses the other: it is a diagram of the three-sphere. -/
def glueDualSolidTorus : HeegaardRegionSystem (1 + 1) (Unit ⊕ Unit)
    (GlueRegion dualSolidTorus solidTorus) Unit :=
  glue dualSolidTorus solidTorus (Equiv.emptySum _ _) isOppositeBoundary_dualSolidTorus_solidTorus
    isPointCovered_dualSolidTorus isPointCovered_solidTorus

/-- `glueDualSolidTorus` is the gluing of `dualSolidTorus` to `solidTorus`. -/
theorem glueDualSolidTorus_def :
    glueDualSolidTorus = glue dualSolidTorus solidTorus (Equiv.emptySum _ _)
      isOppositeBoundary_dualSolidTorus_solidTorus isPointCovered_dualSolidTorus
      isPointCovered_solidTorus :=
  (rfl)

/-- **The glued diagram has a single region**: across the boundary, the basepoint regions are
joined, the interval between the points `0` and `1` joins the region `0` of the dual solid torus to
the region `1` of the solid torus, and the interval between the points `1` and `2` joins the
regions `1` of both. -/
instance : Subsingleton (GlueRegion dualSolidTorus solidTorus) := by
  have hL0 : glueRegionLeft dualSolidTorus solidTorus 0 =
      glueRegionRight dualSolidTorus solidTorus 0 := by
    simpa [dualSolidTorus_borderRegion, solidTorus_borderRegion] using
      glueRegionLeft_borderRegion dualSolidTorus solidTorus 0
  have hR1 : glueRegionLeft dualSolidTorus solidTorus 0 =
      glueRegionRight dualSolidTorus solidTorus 1 := by
    simpa [dualSolidTorus_borderRegion, solidTorus_borderRegion] using
      glueRegionLeft_borderRegion dualSolidTorus solidTorus 1
  have hL1 : glueRegionLeft dualSolidTorus solidTorus 1 =
      glueRegionRight dualSolidTorus solidTorus 1 := by
    simpa [dualSolidTorus_borderRegion, solidTorus_borderRegion] using
      glueRegionLeft_borderRegion dualSolidTorus solidTorus 2
  -- Every glued region is the region `0` of the dual solid torus.
  have h (x : GlueRegion dualSolidTorus solidTorus) :
      x = glueRegionLeft dualSolidTorus solidTorus 0 := by
    rcases exists_glueRegionLeft_or_exists_glueRegionRight dualSolidTorus solidTorus x with
      ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> fin_cases r
    exacts [rfl, hL1.trans hR1.symm, hL0.symm, hR1.symm]
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

/-- **The glued diagram has exactly one generator**, the pair of the generators of the two solid
tori, whose occupancies `{1}` and `{0}` are complementary. -/
instance : Unique glueDualSolidTorus.Generator :=
  letI : Unique {x : dualSolidTorus.Generator × solidTorus.Generator //
      dualSolidTorus.occupied x.1 = (solidTorus.occupied x.2)ᶜ} :=
    { default := ⟨default, by rw [occupied_dualSolidTorus, occupied_solidTorus]; decide⟩
      uniq _ := Subsingleton.elim _ _ }
  by
    -- The generators of the glued diagram are those of its intersection data, the gluing of the
    -- intersection data of the two solid tori.
    rw [glueDualSolidTorus_def, glue_toHeegaardIntersectionSystem]
    exact (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv _).unique

/-- **The glued diagram has no nonzero periodic domain**: a periodic domain vanishes on the region
of the basepoint, which is the only region. -/
@[simp]
theorem periodicDomains_glueDualSolidTorus : glueDualSolidTorus.periodicDomains = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun P hP ↦ funext fun r ↦ ?_
  rw [Subsingleton.elim r (glueDualSolidTorus.basepoint ())]
  exact (HeegaardRegionSystem.mem_periodicDomains_iff.1 hP).1 ()

/-- The glued diagram is weakly admissible. -/
theorem weaklyAdmissible_glueDualSolidTorus : glueDualSolidTorus.WeaklyAdmissible :=
  HeegaardRegionSystem.weaklyAdmissible_of_periodicDomains_eq_bot periodicDomains_glueDualSolidTorus

/-- **The hat differential of the glued diagram vanishes**, for every choice of Euler
characteristics of the regions: the diagram is weakly admissible with a single generator, so no
domain from the generator to itself is counted. -/
@[simp]
theorem hatDifferential_glueDualSolidTorus (χ : GlueRegion dualSolidTorus solidTorus → ℤ) :
    glueDualSolidTorus.hatDifferential χ = 0 :=
  HeegaardRegionSystem.hatDifferential_eq_zero_iff.2 fun x y ↦ by
    rw [Subsingleton.elim y x]
    exact weaklyAdmissible_glueDualSolidTorus.hatCoefficient_self χ x

/-- The hat differential of the glued diagram squares to zero, since it vanishes. -/
theorem hatDifferential_glueDualSolidTorus_comp_self_eq_zero
    (χ : GlueRegion dualSolidTorus solidTorus → ℤ) :
    glueDualSolidTorus.hatDifferential χ ∘ₗ glueDualSolidTorus.hatDifferential χ = 0 := by
  rw [hatDifferential_glueDualSolidTorus, LinearMap.zero_comp]

/-- **The hat homology of the glued diagram has rank one**, the rank of `\widehat{HF}(S³)`: the hat
differential vanishes, so the homology is spanned by the single generator. -/
theorem finrank_hatHomology_glueDualSolidTorus (χ : GlueRegion dualSolidTorus solidTorus → ℤ) :
    Module.finrank (ZMod 2)
      (glueDualSolidTorus.hatHomology χ
        (hatDifferential_glueDualSolidTorus_comp_self_eq_zero χ)) = 1 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      (hatDifferential_glueDualSolidTorus χ), Fintype.card_unique]

/-! ### Gluing the mirror solid torus -/

/-- **The mirror solid torus and the solid torus have opposite boundaries**: the mirror solid
torus has the arcs of the dual solid torus. -/
theorem isOppositeBoundary_mirrorSolidTorus_solidTorus :
    IsOppositeBoundary mirrorSolidTorus solidTorus := by
  refine isOppositeBoundary_iff.2 fun c ↦ ?_
  rw [solidTorus_arcEnd, mirrorSolidTorus_arcEnd]
  rcases c with a | a <;> fin_cases a <;> decide

/-- Every region of the mirror solid-torus diagram lies beside its `β`-circle. -/
theorem isPointCovered_mirrorSolidTorus : mirrorSolidTorus.IsPointCovered :=
  isPointCovered_iff.2 fun r ↦ ⟨(), by fin_cases r <;> simp⟩

/-- **The closed diagram of genus two glued from a solid torus and its mirror image**: the mirror
solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.mirrorSolidTorus` glued to the
solid-torus diagram `TauCeti.BorderedHeegaardRegionSystem.solidTorus` along their boundaries, with
the glued `α`-circle `a` made of the two arcs `a`. Both of its `β`-circles meet the `α`-circle `0`
once and miss the `α`-circle `1`: it is a diagram of the double `S¹ × S²` of the solid torus. -/
def glueMirrorSolidTorus : HeegaardRegionSystem (1 + 1) (Unit ⊕ Unit)
    (GlueRegion mirrorSolidTorus solidTorus) Unit :=
  glue mirrorSolidTorus solidTorus (Equiv.emptySum _ _)
    isOppositeBoundary_mirrorSolidTorus_solidTorus isPointCovered_mirrorSolidTorus
    isPointCovered_solidTorus

/-- `glueMirrorSolidTorus` is the gluing of `mirrorSolidTorus` to `solidTorus`. -/
theorem glueMirrorSolidTorus_def :
    glueMirrorSolidTorus = glue mirrorSolidTorus solidTorus (Equiv.emptySum _ _)
      isOppositeBoundary_mirrorSolidTorus_solidTorus isPointCovered_mirrorSolidTorus
      isPointCovered_solidTorus :=
  (rfl)

/-- **The diagram glued from the mirror solid torus has no generator**: the generators of both
solid tori occupy the arc `0`, so their occupancies are not complementary, and the `α`-circle `1`
meets no `β`-circle. -/
instance : IsEmpty glueMirrorSolidTorus.Generator := by
  -- The generators of the glued diagram are those of its intersection data, the gluing of the
  -- intersection data of the two solid tori.
  rw [glueMirrorSolidTorus_def, glue_toHeegaardIntersectionSystem,
    (BorderedHeegaardIntersectionSystem.glueGeneratorEquiv _).isEmpty_congr]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
  rw [occupied_mirrorSolidTorus, occupied_solidTorus] at hx
  exact absurd hx (by decide)

/-- **The diagram glued from the mirror solid torus is not weakly admissible**: the regions `1` of
the two solid tori, which meet the boundary in the same two intervals, glue to a nonzero periodic
domain with no negative coefficient, bounded by the two `β`-circles and the `α`-circle `1`. -/
theorem not_weaklyAdmissible_glueMirrorSolidTorus : ¬glueMirrorSolidTorus.WeaklyAdmissible := by
  have h (i : Fin 5) : (Pi.single 1 1 : Fin 2 → ℤ) (mirrorSolidTorus.borderRegion i) =
      (Pi.single 1 1 : Fin 2 → ℤ) (solidTorus.borderRegion i.rev) := by
    rw [mirrorSolidTorus_borderRegion, solidTorus_borderRegion]
    fin_cases i <;> rfl
  set P := GlueRegion.lift mirrorSolidTorus solidTorus _ _ h
  have hP : P ∈ glueMirrorSolidTorus.periodicDomains := by
    rw [glueMirrorSolidTorus_def, mem_periodicDomains_glue_iff,
      mem_periodicDomains_mirrorSolidTorus_iff, mem_periodicDomains_solidTorus_iff]
    simp [P]
  refine HeegaardRegionSystem.not_weaklyAdmissible_of_mem_periodicDomains hP (fun x ↦ ?_) ?_
  · rcases exists_glueRegionLeft_or_exists_glueRegionRight mirrorSolidTorus solidTorus x with
      ⟨r, rfl⟩ | ⟨r, rfl⟩ <;> simp [P, Pi.single_apply, apply_ite]
  · intro h0
    have := congrFun h0 (glueRegionLeft mirrorSolidTorus solidTorus 1)
    simp [P] at this

/-- The hat differential of the diagram glued from the mirror solid torus vanishes: it has no
generator. -/
@[simp]
theorem hatDifferential_glueMirrorSolidTorus (χ : GlueRegion mirrorSolidTorus solidTorus → ℤ) :
    glueMirrorSolidTorus.hatDifferential χ = 0 :=
  HeegaardRegionSystem.hatDifferential_eq_zero_iff.2 fun x ↦ isEmptyElim x

/-- The hat differential of the diagram glued from the mirror solid torus squares to zero, since it
vanishes. -/
theorem hatDifferential_glueMirrorSolidTorus_comp_self_eq_zero
    (χ : GlueRegion mirrorSolidTorus solidTorus → ℤ) :
    glueMirrorSolidTorus.hatDifferential χ ∘ₗ glueMirrorSolidTorus.hatDifferential χ = 0 := by
  rw [hatDifferential_glueMirrorSolidTorus, LinearMap.zero_comp]

/-- **The hat homology of the diagram glued from the mirror solid torus vanishes**, while
`\widehat{HF}(S¹ × S²)` has rank two. This diagram is not weakly admissible
(`TauCeti.BorderedHeegaardRegionSystem.not_weaklyAdmissible_glueMirrorSolidTorus`), so its hat
homology need not be the Floer homology of the glued manifold: as in the pairing theorem, the
diagrams must first be made admissible, for instance by an isotopy of a `β`-circle across an
`α`-circle. -/
theorem finrank_hatHomology_glueMirrorSolidTorus (χ : GlueRegion mirrorSolidTorus solidTorus → ℤ) :
    Module.finrank (ZMod 2)
      (glueMirrorSolidTorus.hatHomology χ
        (hatDifferential_glueMirrorSolidTorus_comp_self_eq_zero χ)) = 0 := by
  rw [HeegaardRegionSystem.finrank_hatHomology_of_hatDifferential_eq_zero
      (hatDifferential_glueMirrorSolidTorus χ), Fintype.card_eq_zero]

end BorderedHeegaardRegionSystem

end TauCeti
