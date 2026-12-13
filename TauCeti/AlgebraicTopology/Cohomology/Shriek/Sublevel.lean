/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Lefschetz
public import TauCeti.Geometry.Manifold.Morse.Deformation.Collar
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic

/-!
# Shriek maps of regular sublevels

Let `f` be a smooth real function on a boundaryless manifold `M` of dimension `n + 1`, `c` a
regular value of `f` and `X = {f ≤ c}` compact, such as the closure of the domain `{F < c}` in a
cotangent bundle bounded by a regular level `F⁻¹(c)`. Then `X` is a compact space with collared
boundary and manifold interior: its interior is the open sublevel `U = {f < c}`, an open subset of
`M` (`TauCeti.range_inclusion_eq_compl_range_levelInclusion`), and its boundary `f⁻¹(c)` is collared
(`TauCeti.isCollared_levelInclusion_of_compactSpace`) and is a manifold of dimension `n`
(`TauCeti.regularLevelChartedSpace`). So for an orientation of `U` and a continuous map
`π : M → Q` to a closed oriented manifold, the shriek map

`π_! = D_X ∘ π^* ∘ D_Q⁻¹ : H_q(Q; L) → H_{q'}(X, ∂X; L)`

of the restriction of `π` to `X` is defined through Lefschetz duality of `X`
(`TauCeti.HomologicalOrientation.shriekIntoRel`), and Proposition 5.13 of Barraud, Damian,
Humilière and Oancea holds for it
(`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`): if
`φ : S → M` maps a closed oriented manifold of the dimension of `Q` into `X` and
`(π ∘ φ)_*[S] = d • [Q]`, then every class killed by `π_!` is killed by `d`.

For the projection `π : T*Q → Q` of a cotangent bundle, with `U` oriented by the symplectic form,
this is the `d`-torsion of the kernel of the map `π_{U!}` of the cotangent criterion for the
domain `{F < c}` bounded by a regular level `F⁻¹(c)` of a smooth `F : T*Q → ℝ` with compact sublevel
`{F ≤ c}` and `F ≤ c` on `φ(S)`
(`TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`). When `{F ≤ c}` lies
in the interior of a codisc bundle `W`, this `π_{U!}` is the Thom isomorphism of `W` followed by the
excision shriek map `j_{U!}` (`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`).

## Main results

* `TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`: the kernel of
  the shriek map `π_! : H_q(Q; L) → H_{q'}({f ≤ c}, f⁻¹(c); L)` is `d`-torsion.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.13 and its proof.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality).
-/

public section

noncomputable section

open AlgebraicTopology Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace HomologicalOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {c : ℝ}
  [CompactSpace {x | f x ≤ c}] {U : TopologicalSpace.Opens M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' U] {n : ℕ}
  {Q S : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F Q] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G S] {k : ℕ}

/-- **The kernel of the shriek map of a regular sublevel is `d`-torsion** (Barraud–Damian–
Humilière–Oancea, Proposition 5.13). Let `f` be a smooth function on a boundaryless manifold `M`
of dimension `n + 1`, `c` a regular value of `f` with compact sublevel `X = {f ≤ c}`, and `o` an
orientation of the open sublevel `U = {f < c}`. Let `π : M → Q` and `φ : S → M` be continuous,
with `S` and `Q` closed oriented manifolds of dimension `k`, `f ≤ c` on `φ(S)`, and
`(π ∘ φ)_*[S] = d • [Q]`. Then every class `y ∈ H_q(Q; L)` killed by the shriek map
`π_! : H_q(Q; L) → H_{q'}(X, f⁻¹(c); L)` of the restriction of `π` to `X` satisfies `d • y = 0`. -/
theorem zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsRegularValue I 𝓘(ℝ) f c) (hU : ∀ x, x ∈ U ↔ f x < c)
    (o : HomologicalOrientation U E' (n + 1)) (hn : finrank ℝ E' = n + 1)
    (hE : finrank ℝ E = n + 1) (oQ : HomologicalOrientation Q F k) (hk : finrank ℝ F = k)
    (oS : HomologicalOrientation S G k) (hl : finrank ℝ G = k) (L : ModuleCat.{0} ℤ)
    {p q q' : ℕ} (π : C(M, Q)) (φ : C(S, M)) (hφ : ∀ s, f (φ s) ≤ c) (hq : p + q = k)
    (hq' : p + q' = n + 1) {d : ℤ}
    (hd : oS.mapFundamentalClass hl (π.comp φ) = d • oQ.fundamentalClass hk)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : o.shriekIntoRel hn
      (.inclusion (fun x hx ↦ ((hU x).1 hx).le) (U.isOpen.preimage continuous_subtypeVal))
      (range_inclusion_eq_compl_range_levelInclusion hU _)
      (isCollared_levelInclusion_of_compactSpace hf hc)
      oQ hk L (π.restrict {x | f x ≤ c}) hq hq' y = 0) :
    d • y = 0 := by
  -- The boundary `f⁻¹(c)` is a manifold of dimension `n`, as Lefschetz duality of `X` requires.
  let := regularLevelChartedSpace (fun _ _ ↦ hf.contMDiffAt.of_le (by simp)) hc
    (by rw [hE, finrank_self, Nat.add_sub_cancel] : finrank ℝ E - finrank ℝ ℝ = n)
  have hcomp : (π.restrict {x | f x ≤ c}).comp (φ.codRestrict _ hφ) = π.comp φ := by
    ext
    simp
  rw [← hcomp] at hd
  exact o.zsmul_eq_zero_of_shriekIntoRel_eq_zero hn _ _ _ oQ hk L (G := Fin n → ℝ)
    (by rw [finrank_fin_fun]) oS hl (π.restrict {x | f x ≤ c}) (φ.codRestrict _ hφ) hq hq' hd hy

end HomologicalOrientation

end TauCeti
