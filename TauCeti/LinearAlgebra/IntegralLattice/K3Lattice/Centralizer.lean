/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.K3Lattice.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Surjectivity

/-!
# Isometries of the K3 lattice commuting with the Enriques involution

Let `Λ = U ⊕ M ⊕ M` be the K3 lattice, `M = U ⊕ E₈(-1)`, with the Enriques involution
`ι(u, m, m') = (-u, m', m)`, its invariant lattice `S = M(2) = U(2) ⊕ E₈(-2)` and its
anti-invariant lattice `T = U ⊕ M(2)` (`TauCeti.IntegralLattice.k3Lattice`,
`TauCeti.IntegralLattice.k3EnriquesInvolution`). Over `ℚ`, `Λ` splits as `S_ℚ × T_ℚ`
(`TauCeti.IntegralLattice.k3EnriquesEigenEquiv`), and `ι` acts there by `(m, t) ↦ (m, -t)`.

This file describes the isometries of `Λ` commuting with `ι`. Such an isometry preserves both
eigenspaces, so it is `(m, t) ↦ (g m, h t)` for a pair of integral isometries `g ∈ O(S)` and
`h ∈ O(T)`, and conversely every isometry of this form commutes with `ι`
(`TauCeti.IntegralLattice.commute_k3EnriquesInvolution_iff`). Since `Λ` is glued from `S` and `T`
along an isometry `γ` from the discriminant form of `S` to the negative of that of `T`, the pairs
that occur are exactly those with `γ ∘ g_A = h_A ∘ γ` on the discriminant groups
(`TauCeti.IntegralLattice.exists_forall_exists_isometry_k3Lattice_iff`).

Both `O(S) → O(q_S)` and `O(T) → O(q_T)` are surjective
(`TauCeti.IntegralLattice.discriminantOrthogonalHom_surjective_of_isometry_scale_two` and
`discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two`),
so every isometry of `T`, and every isometry of `S`, is the restriction of an isometry of `Λ`
commuting with `ι`. An isometry of `T` extends by the identity on `S` exactly when it acts trivially
on the discriminant group of `T`, that is, lies in its discriminant kernel; symmetrically for `S`.

For a K3 surface with an involution whose quotient is an Enriques surface, these are the changes
of marking compatible with the involution: every isometry of the anti-invariant lattice is
realised by one, and those fixing the invariant lattice pointwise realise exactly the discriminant
kernel of `T`.

## Main results

* `TauCeti.IntegralLattice.commute_k3EnriquesInvolution_iff`: the isometries of `Λ` commuting with
  `ι` are those acting by a pair `(g, h) ∈ O(S) × O(T)` on `S_ℚ × T_ℚ`.
* `TauCeti.IntegralLattice.exists_forall_exists_isometry_k3Lattice_iff`: the extension criterion
  `γ ∘ g_A = h_A ∘ γ` for such pairs.
* `TauCeti.IntegralLattice.exists_commute_k3EnriquesInvolution_apply_k3EnriquesAntiInvariantMap`
  and `TauCeti.IntegralLattice.exists_commute_k3EnriquesInvolution_apply_k3EnriquesInvariantMap`:
  every isometry of `T`, and every isometry of `S`, extends to an isometry of `Λ` commuting with
  `ι`.
* `TauCeti.IntegralLattice.mem_discriminantKernel_antiInvariant_iff_exists_isometry_k3Lattice` and
  `TauCeti.IntegralLattice.mem_discriminantKernel_invariant_iff_exists_isometry_k3Lattice`: an
  isometry of `T` (of `S`) extends by the identity on the other eigenlattice exactly when it lies
  in the discriminant kernel.

## References

* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2.
* D. Huybrechts, *Lectures on K3 surfaces*, Chapter 14, §2.2.
* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.6 and
  Theorem 3.6.3.
-/

public section

namespace TauCeti.IntegralLattice

/-- An isometry of `Λ` acts by `(m, t) ↦ (g m, h t)` on the rational splitting `S_ℚ × T_ℚ` exactly
when it acts by `g` on the invariant embedding and by `h` on the anti-invariant embedding. -/
theorem forall_apply_k3EnriquesEigenEquiv_iff (F : Isometry k3Lattice k3Lattice)
    (g : Isometry ((2 : ℤ) • enriquesNumericalLattice) ((2 : ℤ) • enriquesNumericalLattice))
    (h : Isometry (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
      (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))) :
    (∀ p, F (k3EnriquesEigenEquiv p) = k3EnriquesEigenEquiv (g p.1, h p.2)) ↔
      (∀ m, F (k3EnriquesInvariantMap m) = k3EnriquesInvariantMap (g m)) ∧
        ∀ t, F (k3EnriquesAntiInvariantMap t) = k3EnriquesAntiInvariantMap (h t) := by
  refine ⟨fun hF ↦ ⟨fun m ↦ ?_, fun t ↦ ?_⟩, fun hF p ↦ ?_⟩
  · rw [← k3EnriquesEigenEquiv_mk_zero, ← k3EnriquesEigenEquiv_mk_zero, hF, map_zero]
  · rw [← k3EnriquesEigenEquiv_zero_mk, ← k3EnriquesEigenEquiv_zero_mk, hF, map_zero]
  · rw [k3EnriquesEigenEquiv_eq_add, k3EnriquesEigenEquiv_eq_add, map_add, hF.1, hF.2]

/-- The K3 lattice is isometric, through the inverse of the rational splitting, to the lattice
glued from `S` and `T` along some discriminant anti-isometry; the inverse isometry is then the
rational splitting itself. -/
private theorem exists_isometry_glueAlongDiscriminant_k3Lattice :
    ∃ (γ : FiniteQuadraticModule.Isometry
        (((2 : ℤ) • enriquesNumericalLattice).discriminantQuadraticModule
          (isEven_enriquesNumericalLattice.smul 2))
        (discriminantQuadraticModule
          (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
          ((isEven_orthogonalSum_iff _ _).mpr
            ⟨isEven_hyperbolicPlane, isEven_enriquesNumericalLattice.smul 2⟩)).neg)
      (Φ : Isometry k3Lattice (((2 : ℤ) • enriquesNumericalLattice).glueAlongDiscriminant
        (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)) _ _ γ)),
      (∀ x, Φ x = k3EnriquesEigenEquiv.symm x) ∧ ∀ y, Φ.symm y = k3EnriquesEigenEquiv y := by
  obtain ⟨γ, hγ⟩ := exists_transport_k3Lattice_eq_glueAlongDiscriminant
  let Φ : Isometry k3Lattice _ := (k3Lattice.transportIsometry _).trans (Isometry.ofEq hγ)
  have hΦ (x) : Φ x = k3EnriquesEigenEquiv.symm x := by
    rw [Isometry.trans_apply, Isometry.ofEq_apply, transportIsometry_apply]
  refine ⟨γ, Φ, hΦ, fun y ↦ ?_⟩
  rw [← Φ.symm_apply_apply (k3EnriquesEigenEquiv y), hΦ, LinearEquiv.symm_apply_apply]

/-- **Isometries commuting with the Enriques involution.** An isometry `F` of the K3 lattice
commutes with `ι` exactly when it acts on the rational splitting `S_ℚ × T_ℚ` by
`(m, t) ↦ (g m, h t)` for integral isometries `g` of `S = U(2) ⊕ E₈(-2)` and `h` of
`T = U ⊕ U(2) ⊕ E₈(-2)`. -/
theorem commute_k3EnriquesInvolution_iff (F : Isometry k3Lattice k3Lattice) :
    Commute F k3EnriquesInvolution ↔
      ∃ (g : Isometry ((2 : ℤ) • enriquesNumericalLattice) ((2 : ℤ) • enriquesNumericalLattice))
        (h : Isometry (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
          (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))),
        ∀ p, F (k3EnriquesEigenEquiv p) = k3EnriquesEigenEquiv (g p.1, h p.2) := by
  refine ⟨fun hF ↦ ?_, fun ⟨g, h, hgh⟩ ↦ ?_⟩
  · -- Transport `F` to the glued lattice, where it preserves both coordinate spaces because it
    -- preserves the two eigenspaces of `ι`, and restrict it to the two summands.
    obtain ⟨γ, Φ, hΦ, hΦs⟩ := exists_isometry_glueAlongDiscriminant_k3Lattice
    have hF' (p) : Φ.conjMulEquiv F p = k3EnriquesEigenEquiv.symm (F (k3EnriquesEigenEquiv p)) := by
      rw [Isometry.conjMulEquiv_apply, hΦs, hΦ]
    have hι (x) : k3EnriquesInvolution (F x) = F (k3EnriquesInvolution x) := by
      rw [← Isometry.mul_apply, ← hF.eq, Isometry.mul_apply]
    have h1 (v) : (Φ.conjMulEquiv F (v, 0)).2 = 0 := by
      obtain ⟨m, hm⟩ := (k3EnriquesInvolution_apply_eq_self_iff _).mp
        ((hι _).trans (congrArg F (k3EnriquesInvolution_k3EnriquesInvariantMap v)))
      rw [hF', k3EnriquesEigenEquiv_mk_zero, ← hm, k3EnriquesEigenEquiv_symm_k3EnriquesInvariantMap]
    have h2 (w) : (Φ.conjMulEquiv F (0, w)).1 = 0 := by
      obtain ⟨t, ht⟩ := (k3EnriquesInvolution_apply_eq_neg_iff _).mp
        ((hι _).trans ((congrArg F (k3EnriquesInvolution_k3EnriquesAntiInvariantMap w)).trans
          (map_neg F _)))
      rw [hF', k3EnriquesEigenEquiv_zero_mk, ← ht,
        k3EnriquesEigenEquiv_symm_k3EnriquesAntiInvariantMap]
    refine ⟨(Φ.conjMulEquiv F).restrictGlueLeft h1 h2, (Φ.conjMulEquiv F).restrictGlueRight h1 h2,
      fun p ↦ ?_⟩
    have hp := congrArg (fun G ↦ G p)
      ((Φ.conjMulEquiv F).glueAlongDiscriminant_restrictGlueLeft_restrictGlueRight h1 h2)
    simp only [Isometry.glueAlongDiscriminant_apply] at hp
    rw [hp, hF', LinearEquiv.apply_symm_apply]
  · refine Isometry.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := k3EnriquesEigenEquiv.surjective x
    rw [Isometry.mul_apply, Isometry.mul_apply, k3EnriquesInvolution_k3EnriquesEigenEquiv, hgh,
      hgh, k3EnriquesInvolution_k3EnriquesEigenEquiv, map_neg]

/-- **The extension criterion on the K3 lattice.** There is an isometry `γ` from the discriminant
form of `S = U(2) ⊕ E₈(-2)` to the negative of that of `T = U ⊕ U(2) ⊕ E₈(-2)` such that a pair of
integral isometries `g` of `S` and `h` of `T` is induced by an isometry `F` of the K3 lattice,
acting by `(m, t) ↦ (g m, h t)` on the rational splitting `S_ℚ × T_ℚ`, exactly when
`γ ∘ g_A = h_A ∘ γ` on the discriminant group of `S`. -/
theorem exists_forall_exists_isometry_k3Lattice_iff :
    ∃ γ : FiniteQuadraticModule.Isometry
        (((2 : ℤ) • enriquesNumericalLattice).discriminantQuadraticModule
          (isEven_enriquesNumericalLattice.smul 2))
        (discriminantQuadraticModule
          (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
          ((isEven_orthogonalSum_iff _ _).mpr
            ⟨isEven_hyperbolicPlane, isEven_enriquesNumericalLattice.smul 2⟩)).neg,
      ∀ (g : Isometry ((2 : ℤ) • enriquesNumericalLattice) ((2 : ℤ) • enriquesNumericalLattice))
        (h : Isometry (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
          (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))),
        (∃ F : Isometry k3Lattice k3Lattice,
            ∀ p, F (k3EnriquesEigenEquiv p) = k3EnriquesEigenEquiv (g p.1, h p.2)) ↔
          ∀ a, γ (g.discriminantGroupEquiv a) = h.discriminantGroupEquiv (γ a) := by
  obtain ⟨γ, Φ, hΦ, hΦs⟩ := exists_isometry_glueAlongDiscriminant_k3Lattice
  refine ⟨γ, fun g h ↦ ⟨fun ⟨F, hF⟩ ↦ ?_, fun hc ↦ ?_⟩⟩
  · -- Transported to the glued lattice, `F` is `g × h`, so `g × h` preserves the gluing.
    refine (g.mapsTo_prodMap_glueAlongDiscriminant_iff h).mp fun p hp ↦ ?_
    have hFp : Prod.map g h p = Φ (F (Φ.symm p)) := by
      rw [hΦs, hF, hΦ, LinearEquiv.symm_apply_apply, Prod.map_apply]
    rw [SetLike.mem_coe, hFp, Φ.apply_mem_carrier_iff, F.apply_mem_carrier_iff,
      Φ.symm.apply_mem_carrier_iff]
    exact hp
  · refine ⟨Φ.conjMulEquiv.symm (g.glueAlongDiscriminant h hc), fun p ↦ ?_⟩
    rw [Isometry.conjMulEquiv_symm_apply, hΦ, LinearEquiv.symm_apply_apply,
      Isometry.glueAlongDiscriminant_apply, hΦs]

/-- **Isometries of the anti-invariant lattice extend.** Every integral isometry `h` of
`T = U ⊕ U(2) ⊕ E₈(-2)` is the restriction of an isometry of the K3 lattice commuting with the
Enriques involution. The extension acts on `S` by an isometry whose discriminant action matches
that of `h`, which exists because `O(S) → O(q_S)` is surjective. -/
theorem exists_commute_k3EnriquesInvolution_apply_k3EnriquesAntiInvariantMap
    (h : Isometry (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
      (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))) :
    ∃ F : Isometry k3Lattice k3Lattice, Commute F k3EnriquesInvolution ∧
      ∀ t, F (k3EnriquesAntiInvariantMap t) = k3EnriquesAntiInvariantMap (h t) := by
  obtain ⟨γ, hγ⟩ := exists_forall_exists_isometry_k3Lattice_iff
  obtain ⟨g, hg⟩ := Isometry.exists_discriminantGroupEquiv_intertwine_left (e := γ)
    (discriminantOrthogonalHom_surjective_of_isometry_scale_two _ _
      (Isometry.ofEq (by rw [enriquesNumericalLattice_def]))) h
  obtain ⟨F, hF⟩ := (hγ g h).mpr hg
  exact ⟨F, (commute_k3EnriquesInvolution_iff F).mpr ⟨g, h, hF⟩,
    ((forall_apply_k3EnriquesEigenEquiv_iff F g h).mp hF).2⟩

/-- **Isometries of the invariant lattice extend.** Every integral isometry `g` of
`S = U(2) ⊕ E₈(-2)` is the restriction of an isometry of the K3 lattice commuting with the
Enriques involution. The extension acts on `T` by an isometry whose discriminant action matches
that of `g`, which exists because `O(T) → O(q_T)` is surjective. -/
theorem exists_commute_k3EnriquesInvolution_apply_k3EnriquesInvariantMap
    (g : Isometry ((2 : ℤ) • enriquesNumericalLattice) ((2 : ℤ) • enriquesNumericalLattice)) :
    ∃ F : Isometry k3Lattice k3Lattice, Commute F k3EnriquesInvolution ∧
      ∀ m, F (k3EnriquesInvariantMap m) = k3EnriquesInvariantMap (g m) := by
  obtain ⟨γ, hγ⟩ := exists_forall_exists_isometry_k3Lattice_iff
  obtain ⟨h, hh⟩ := Isometry.exists_discriminantGroupEquiv_intertwine_right (e := γ)
    (discriminantOrthogonalHom_surjective_of_isometry_hyperbolicPlane_orthogonalSum_scale_two _ _
      (Isometry.ofEq (by rw [enriquesNumericalLattice_def]))) g
  obtain ⟨F, hF⟩ := (hγ g h).mpr hh
  exact ⟨F, (commute_k3EnriquesInvolution_iff F).mpr ⟨g, h, hF⟩,
    ((forall_apply_k3EnriquesEigenEquiv_iff F g h).mp hF).1⟩

/-- **The discriminant kernel of the anti-invariant lattice.** An integral isometry `h` of
`T = U ⊕ U(2) ⊕ E₈(-2)` extends to an isometry of the K3 lattice fixing the invariant lattice
pointwise exactly when `h` acts trivially on the discriminant group of `T`. -/
theorem mem_discriminantKernel_antiInvariant_iff_exists_isometry_k3Lattice
    (h : Isometry (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
      (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))) :
    h ∈ Isometry.discriminantKernel
        (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)) ↔
      ∃ F : Isometry k3Lattice k3Lattice,
        (∀ m, F (k3EnriquesInvariantMap m) = k3EnriquesInvariantMap m) ∧
          ∀ t, F (k3EnriquesAntiInvariantMap t) = k3EnriquesAntiInvariantMap (h t) := by
  obtain ⟨γ, hγ⟩ := exists_forall_exists_isometry_k3Lattice_iff
  rw [← Isometry.discriminantGroupEquiv_intertwine_refl_left_iff (e := γ), ← hγ]
  exact exists_congr fun F ↦ by
    simpa only [Isometry.refl_apply] using forall_apply_k3EnriquesEigenEquiv_iff F (.refl _) h

/-- **The discriminant kernel of the invariant lattice.** An integral isometry `g` of
`S = U(2) ⊕ E₈(-2)` extends to an isometry of the K3 lattice fixing the anti-invariant lattice
pointwise exactly when `g` acts trivially on the discriminant group of `S`. -/
theorem mem_discriminantKernel_invariant_iff_exists_isometry_k3Lattice
    (g : Isometry ((2 : ℤ) • enriquesNumericalLattice) ((2 : ℤ) • enriquesNumericalLattice)) :
    g ∈ Isometry.discriminantKernel ((2 : ℤ) • enriquesNumericalLattice) ↔
      ∃ F : Isometry k3Lattice k3Lattice,
        (∀ m, F (k3EnriquesInvariantMap m) = k3EnriquesInvariantMap (g m)) ∧
          ∀ t, F (k3EnriquesAntiInvariantMap t) = k3EnriquesAntiInvariantMap t := by
  obtain ⟨γ, hγ⟩ := exists_forall_exists_isometry_k3Lattice_iff
  rw [← Isometry.discriminantGroupEquiv_intertwine_refl_right_iff (e := γ), ← hγ]
  exact exists_congr fun F ↦ by
    simpa only [Isometry.refl_apply] using forall_apply_k3EnriquesEigenEquiv_iff F g (.refl _)

end TauCeti.IntegralLattice
