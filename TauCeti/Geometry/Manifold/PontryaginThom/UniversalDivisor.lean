/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.DivisorLine

/-!
# The divisor line of a family of framed tubes

Let `τ i : S i × ℂ → B` be finitely many framed tubes with pairwise disjoint images and compact
cores `Cᵢ`, and `𝒪(D)` the line bundle of the cycle `D = Σ mᵢ Cᵢ`
(`TauCeti.tubeDivisorCore`). Its first Chern class is the weighted sum of the Thom classes of the
tubes (`TauCeti.lineFirstChernClass_tubeDivisorCore`), and it is natural under maps pulling tubes
back to tubes (`TauCeti.singularCohomologyMap_lineFirstChernClass_tubeDivisorCore`). This file
applies this to families of cycles over a parameter space, as in the universal divisor line of
Taubes's comparison of Seiberg–Witten and Gromov invariants.

Let `P` be a parameter space and `T i : (S i × P) × ℂ → X × P` framed tubes of `X × P` over `P`,
that is, preserving the parameter: `(T i ((x, p), v)).2 = p`. They describe a family of cycles
`D_p = Σ mᵢ Cᵢ(p)` of `X`, parametrized by `p ∈ P`, and the line `𝒪(D)` of the cores of the `T i`
is the universal divisor line over `X × P`, whose class is pinned by the Thom classes of the
universal cycle, not only by its fibres.

* At each parameter `p`, the slices `tubeSlice (T i) p : (x, v) ↦ (T i ((x, p), v)).1` are framed
  tubes of `X` around the cores of `D_p` (`TauCeti.IsFramedTube.tubeSlice`), and the restriction
  of the universal divisor line to `X × {p}` has the class of the line of `D_p` when `P` is
  compact and Hausdorff:
  `c₁(𝒪(D))|_(X × {p}) = c₁(𝒪(D_p))`
  (`TauCeti.singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore`).
* Consequently the class `c₁(𝒪(D_p))` is the same for all parameters in one path component of `P`
  (`TauCeti.lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined`), with no compactness of
  `P`: pulled back along a path, the family lives over the compact interval. A continuously moving
  cycle keeps the class of its line.
* Along a continuous map `r : P' → P` of compact parameter spaces, such as the inclusion of a
  refinement, the family pulls back to the framed tubes `tubeBaseChange (T i) r` of `X × P'`
  (`TauCeti.IsFramedTube.tubeBaseChange`), whose universal divisor line has the class pulled back
  along `X × P' → X × P`
  (`TauCeti.singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore`).

## Main results

* `TauCeti.singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore`: the universal divisor
  line restricts on `X × {p}` to the class of the line of `D_p`.
* `TauCeti.lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined`: the class of the line of
  `D_p` is constant along paths in `P`.
* `TauCeti.singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore`: the universal divisor
  line is compatible with pullback of parameters.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the universal divisor line over the configuration spaces).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics
  82, Springer, 1982, §6 and §12 (the Thom class of a tube and the Poincaré dual of a zero set).
-/

public section

noncomputable section

open CategoryTheory Function Module Set Topology

namespace TauCeti

/-! ### The universal divisor line of a family -/

section Family

variable {X P P' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace P] {ι : Type*}
  [Finite ι] {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
  {F : ∀ i, S i × P → X × P} {T : ∀ i, (S i × P) × ℂ → X × P}
  (h : ∀ i, IsFramedTube (F i) (T i)) (hT : ∀ i q, (T i q).2 = q.1.2)
  (hd : Pairwise (Disjoint on fun i ↦ range (T i))) (m : ι → ℕ)

/-- **The universal divisor line restricts on fibres to the divisor lines of the slices.** Let
`T i` be framed tubes of `X × P` preserving the parameter, with pairwise disjoint images, and
`𝒪(D)` the line of their cores, weighted by `m i`. At each parameter `p`, the restriction of
`c₁(𝒪(D))` to `X × {p}` is the class of the line `𝒪(D_p)` of the cores of the slices of the
`T i` at `p`, with the same weights. -/
theorem singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore [T2Space P]
    [CompactSpace P] (p : P) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun x : X ↦ (x, p), by fun_prop⟩) 2
        (lineFirstChernClass ℂ
          (tubeDivisorCore h hd (isClosed_iUnion_range_of_isFramedTube h) m).Fiber
          (finrank_self ℂ)) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p)
          (pairwise_disjoint_range_tubeSlice hT hd p)
          (isClosed_iUnion_range_of_isFramedTube fun i ↦ (h i).tubeSlice (hT i) p) m).Fiber
        (finrank_self ℂ) :=
  singularCohomologyMap_lineFirstChernClass_tubeDivisorCore h hd _ m
    (fun i ↦ (h i).tubeSlice (hT i) p) _ _ (φ := fun _ x ↦ (x, p))
    (fun i x v ↦ Prod.ext (tubeSlice_apply _ _ _ _) (hT i ((x, p), v)).symm)
    fun i ↦ (range_tubeSlice (hT i) p).superset

include hd in
/-- **The class of the divisor line is constant along paths of parameters.** For framed tubes
`T i` of `X × P` preserving the parameter, with pairwise disjoint images, the lines of the cycles
`D_p` and `D_q` of the slices at two parameters joined by a path have the same first Chern
class. -/
theorem lineFirstChernClass_tubeDivisorCore_tubeSlice_eq_of_joined {p q : P} (hpq : Joined p q) :
    lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p)
          (pairwise_disjoint_range_tubeSlice hT hd p)
          (isClosed_iUnion_range_of_isFramedTube fun i ↦ (h i).tubeSlice (hT i) p) m).Fiber
        (finrank_self ℂ) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) q)
          (pairwise_disjoint_range_tubeSlice hT hd q)
          (isClosed_iUnion_range_of_isFramedTube fun i ↦ (h i).tubeSlice (hT i) q) m).Fiber
        (finrank_self ℂ) := by
  -- Pull the family back along a path from `p` to `q`, to a family over the compact interval.
  let γ := hpq.somePath
  have h' := fun i ↦ (h i).tubeBaseChange (hT i) γ.continuous
  have hd' := pairwise_disjoint_range_tubeBaseChange hT hd γ
  -- The slices at the ends of the path are the restrictions of the pulled-back family to its
  -- fibres, since the slice of `tubeBaseChange (T i) γ` at `t` is the slice of `T i` at `γ t`
  -- (`tubeSlice_tubeBaseChange`). The bodies of `tubeSlice` and `tubeBaseChange` are not exposed,
  -- so this identification of the divisor lines is a rewrite rather than definitional.
  have hend (t : unitInterval) (p : P) (ht : γ t = p) :
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨fun x : X ↦ (x, t), by fun_prop⟩) 2
          (lineFirstChernClass ℂ
            (tubeDivisorCore h' hd' (isClosed_iUnion_range_of_isFramedTube h') m).Fiber
            (finrank_self ℂ)) =
        lineFirstChernClass ℂ
          (tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) p)
            (pairwise_disjoint_range_tubeSlice hT hd p)
            (isClosed_iUnion_range_of_isFramedTube fun i ↦ (h i).tubeSlice (hT i) p) m).Fiber
          (finrank_self ℂ) := by
    subst ht
    rw [show tubeDivisorCore (fun i ↦ (h i).tubeSlice (hT i) (γ t)) _ _ m =
        tubeDivisorCore (fun i ↦ (h' i).tubeSlice snd_tubeBaseChange t)
          (pairwise_disjoint_range_tubeSlice (fun _ ↦ snd_tubeBaseChange) hd' t) _ m by
      simp only [tubeSlice_tubeBaseChange]]
    exact singularCohomologyMap_prodMk_lineFirstChernClass_tubeDivisorCore h'
      (fun _ ↦ snd_tubeBaseChange) hd' m t
  rw [← hend 0 p γ.source, ← hend 1 q γ.target]
  -- The inclusions of `X × {0}` and `X × {1}` are homotopic.
  let H : TopCat.Homotopy
      (TopCat.ofHom (⟨fun x : X ↦ (x, 0), by fun_prop⟩ : C(X, X × unitInterval)))
      (TopCat.ofHom ⟨fun x ↦ (x, 1), by fun_prop⟩) :=
    { toFun := fun z ↦ (z.2, z.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  rw [TopCat.Homotopy.congr_singularCohomologyMap H]

/-- **The universal divisor line is compatible with pullback of parameters.** Let `T i` be framed
tubes of `X × P` preserving the parameter, with pairwise disjoint images, and `r : P' → P` a
continuous map of compact parameter spaces. Then `X × P' → X × P` pulls the class of the line of
the cores of the `T i` back to the class of the line of the cores of their pullbacks along `r`,
with the same weights. -/
theorem singularCohomologyMap_prodMap_lineFirstChernClass_tubeDivisorCore [T2Space P]
    [CompactSpace P] [TopologicalSpace P'] [T2Space P'] [CompactSpace P'] (r : C(P', P)) :
    TopCat.singularCohomologyMap (TopCat.ofHom ((ContinuousMap.id X).prodMap r)) 2
        (lineFirstChernClass ℂ
          (tubeDivisorCore h hd (isClosed_iUnion_range_of_isFramedTube h) m).Fiber
          (finrank_self ℂ)) =
      lineFirstChernClass ℂ
        (tubeDivisorCore (fun i ↦ (h i).tubeBaseChange (hT i) r.continuous)
          (pairwise_disjoint_range_tubeBaseChange hT hd r)
          (isClosed_iUnion_range_of_isFramedTube fun i ↦
            (h i).tubeBaseChange (hT i) r.continuous) m).Fiber
        (finrank_self ℂ) :=
  singularCohomologyMap_lineFirstChernClass_tubeDivisorCore h hd _ m
    (fun i ↦ (h i).tubeBaseChange (hT i) r.continuous) _ _
    (φ := fun _ y ↦ (y.1, r y.2)) (fun i x v ↦ prodMap_tubeBaseChange (hT i) (x, v))
    fun i ↦ (range_tubeBaseChange (hT i)).superset

end Family

end TauCeti
