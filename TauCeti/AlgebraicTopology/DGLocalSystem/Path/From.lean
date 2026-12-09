/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
public import TauCeti.Topology.PathSpace.Moore.From
public import TauCeti.Topology.PathSpace.Moore.From.Map

/-!
# The chains on the based path space as a left module over the loop algebra

For a pointed space `(B, b)`, the Moore loops at `b` act on the Moore paths starting at `b` by
concatenation in front (`TauCeti.MoorePathFrom`). So the normalized cubical chains `C_*(P_b B; R)`
form a differential graded **left** module over the DG algebra `C_*(Ω_b B; R)`
(`TauCeti.pathFromChain_isDGLeftModule`).

The based path space is contractible, by truncation of paths
(`TauCeti.MoorePathFrom.truncateHomotopy`). Hence the augmentation `ε : C_*(P_b B; R) → R` is a
quasi-isomorphism onto `R` with the action of `C_*(Ω_b B; R)` through its augmentation:

* it is linear over the augmentation of the loop algebra,
  `ε (a · m) = ε(a) ε(m)` (`TauCeti.pathFromChainAugmentation_smul`), and so is the push-forward
  along the end point map `P_b B → B` (`TauCeti.cubicalChainModuleLinearMap_endpoint_smul`);
* it vanishes on boundaries (`TauCeti.cubicalChainModuleAugmentation_differential`) and is onto
  (`TauCeti.cubicalChainModuleAugmentation_surjective`);
* a cycle of augmentation zero is a boundary
  (`TauCeti.exists_pathFromChainDifferential_eq_of_augmentation_eq_zero`).

The contracting homotopy is the cone along the truncation homotopy
(`TauCeti.cubicalChainModuleCone`). It is linear over `R` but not over `C_*(Ω_b B; R)`, since
truncation does not commute with concatenation in front.

This is the augmentation of the path fibration `Ω_b B → P_b B → B` against which a semi-free
resolution of `R` over `C_*(Ω_b B; R)` is compared, as in Brown's twisted tensor products.

The Moore paths from `b` to a point `c` are the fibre over `c` of the end point map
`P_b B → B`. Pushing their chains forward along the inclusion
(`TauCeti.cubicalChainModuleLinearMap`) identifies `C_*(P_{b→c} B; R)` with the chains of `P_b B`
supported in that fibre (`TauCeti.cubicalChainModuleLinearMap_injective`,
`TauCeti.range_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom`). Since the inclusion
commutes with the concatenation of loops in front (`TauCeti.MoorePathBetween.toMoorePathFrom_smul`),
the push-forward is linear over `C_*(Ω_b B; R)` (`TauCeti.cubicalChainModuleLinearMap_smul`).
Every path from `b` ends in its path component, so every chain of `P_b B` is supported on the paths
ending in any set containing that component
(`TauCeti.cubicalChainModuleSupportedIn_endpoint_preimage_eq_top`).

A map `φ : B → B'` with `φ b = b'` sends the Moore paths from `b` to those from `b'`
(`TauCeti.MoorePathFrom.map`), compatibly with the action of the loops. So pushing chains forward
along it is semilinear over the morphism `C_*(Ωφ)` of loop chain algebras
(`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_smul`), and it sends linear combinations
of chains with coefficients in `C_*(Ω_b B; R)` to linear combinations with the coefficients mapped
by `C_*(Ωφ)` (`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_linearCombination`).

The monoid `H` is the phantom parameter of `TauCeti.cubicalChainModule`: no monoid acts on the free
end point of a path from `b`, and it plays no role.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4 and §7.1.
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

namespace TauCeti

variable (B : Type*) [TopologicalSpace B] (b : B) (H : Type*) (R : Type*) [CommRing R]

/-- **The chains on the Moore paths from `b` form a differential graded left module over
`C_*(Ω_b B; R)`**: the loops at `b` act by concatenation in front, the chains of dimension `n` lie
in cohomological degree `-n`, and the boundary is the differential. -/
theorem pathFromChain_isDGLeftModule :
    IsDGLeftModule (loopChain_isDGAlgebra B b R)
      (cubicalChainModuleGrading (MoorePathFrom B b) H R)
      (cubicalChainModuleDifferential (MoorePathFrom B b) H R) :=
  cubicalChainModule_isDGLeftModule (MooreLoopSpace B b) (MoorePathFrom B b) H R

variable {B b H R}

/-- **The augmentation of the chains on the based path space is linear over the augmentation of
the loop algebra**: `ε (a · m) = ε(a) ε(m)`. -/
theorem pathFromChainAugmentation_smul (a : loopChainAlgebra B b R)
    (m : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R (a • m) =
      loopChainAugmentation B b R a * cubicalChainModuleAugmentation (MoorePathFrom B b) H R m := by
  rw [loopChainAugmentation_def]
  exact cubicalChainModuleAugmentation_smul a m

/-- **The end point map is linear over the augmentation of the loop chains**: pushing a chain on
the based path space forward to `B` along the end point, `ev_* (a · m) = ε(a) ev_* m` for a chain
`a` on the Moore loops at `b`. -/
theorem cubicalChainModuleLinearMap_endpoint_smul {H' : Type*} (a : loopChainAlgebra B b R)
    (m : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleLinearMap (G' := H') R (MoorePathFrom.endpoint B b) (a • m) =
      loopChainAugmentation B b R a •
        cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) m := by
  rw [loopChainAugmentation_def]
  exact cubicalChainModuleLinearMap_smul_of_apply_smul _ MoorePathFrom.endpoint_leftAct a m

/-- **The augmented chains on the based path space are acyclic**: a cycle of `C_*(P_b B; R)` of
augmentation zero is a boundary. -/
theorem exists_pathFromChainDifferential_eq_of_augmentation_eq_zero
    {m : cubicalChainModule (MoorePathFrom B b) H R}
    (hd : cubicalChainModuleDifferential (MoorePathFrom B b) H R m = 0)
    (hε : cubicalChainModuleAugmentation (MoorePathFrom B b) H R m = 0) :
    ∃ n, cubicalChainModuleDifferential (MoorePathFrom B b) H R n = m :=
  exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero hd hε

/-! ### The chains on a fibre of the end point map -/

/-- **The chains on the paths from `b` to `c` are the chains of `P_b B` supported over `c`**: the
image of the push-forward along the inclusion of the Moore paths from `b` to `c` is the chains
supported in the fibre of the end point map over `c`. -/
theorem range_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom {G : Type*} (c : B) :
    LinearMap.range (cubicalChainModuleLinearMap (G := G) (G' := H) R
      (MoorePathBetween.toMoorePathFrom b c)) =
      cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' {c}) := by
  rw [← MoorePathBetween.range_toMoorePathFrom]
  exact range_cubicalChainModuleLinearMap MoorePathBetween.isEmbedding_toMoorePathFrom.isInducing

variable (H R) in
/-- If `C` contains the path component of `b`, every path from `b` ends in `C`, so every chain on
the based path space is supported on the paths ending in `C`. -/
theorem cubicalChainModuleSupportedIn_endpoint_preimage_eq_top {C : Set B}
    (hC : pathComponent b ⊆ C) :
    cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' C) = ⊤ := by
  rw [Set.eq_univ_of_forall (s := MoorePathFrom.endpoint B b ⁻¹' C) fun γ ↦
    hC (MoorePathFrom.endpoint_mem_pathComponent γ), cubicalChainModuleSupportedIn_univ]

/-! ### The chains on the based path space along a map -/

section Map

variable {B' : Type*} [TopologicalSpace B'] {b' : B'}

/-- Pushing chains on the based path space forward along `φ` is semilinear over `C_*(Ωφ)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_smul (φ : C(B, B')) (hb : φ b = b')
    (a : loopChainAlgebra B b R) (c : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) (a • c) =
      loopChainMap R φ hb a • cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) c := by
  rw [loopChainMap_apply]
  exact cubicalChainModuleLinearMap_smul_map _ _ (MoorePathFrom.map_smul φ hb) a c

/-- **Pushing linear combinations of chains forward along `φ`**: the push-forward of a linear
combination of chains on the based path space is the linear combination of their push-forwards,
with the coefficients mapped by `C_*(Ωφ)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_linearCombination {P : Type*} (φ : C(B, B'))
    (hb : φ b = b') (c : P → cubicalChainModule (MoorePathFrom B b) H R)
    (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)
        (Finsupp.linearCombination (loopChainAlgebra B b R) c u) =
      Finsupp.linearCombination (loopChainAlgebra B' b' R)
        (fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (c x))
        (Finsupp.mapRange (loopChainMap R φ hb) (map_zero _) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => rw [map_add, map_add, hu, hu', Finsupp.mapRange_add (map_add _), map_add]
  | single x a =>
    rw [Finsupp.linearCombination_single, cubicalChainModuleLinearMap_moorePathFromMap_smul,
      Finsupp.mapRange_single, Finsupp.linearCombination_single]

end Map

end TauCeti
