/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Cayley.Path
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.SeamExtension
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Seam-compatible vertical families and compatible structures on a symplectic suspension

Let `φ` be a symplectomorphism of a finite-dimensional manifold `M` with symplectic form `σ`,
let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))` be its mapping torus and let
`X_φ = (ℝ / ℤ)_s × Y_φ` carry the form `Ω = ds ∧ dt + σ_v`. A block almost complex structure on
`X_φ` descends from a vertical family `K_((s,t),x)` of almost complex structures on `T_x M` which
is periodic in `s` and satisfies the seam identity `K_(t + 1) = φ^* K_t`
(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). This file constructs such a
family from a single `σ`-compatible almost complex structure `J₀` on `M`; no `φ`-invariant
structure is needed.

Write `J_k = (φ ^ k)^* J₀` for `k ∈ ℤ` (`TauCeti.SmoothMappingTorus.seamStructure`), which are
all `σ`-compatible, and `J_(k + 1) = φ^* J_k`. The *Cayley collar path* from `J₀` to `J₁ = φ^* J₀`
is the smooth Cayley path between them, reparametrized to be constant for `t ≤ 1/3` and for
`t ≥ 2/3` (`TauCeti.SmoothMappingTorus.seamPath`). The family is the vertical family of its seam
extension `t ↦ (φ ^ ⌊t⌋)^* γ (t - ⌊t⌋)`
(`TauCeti.SmoothMappingTorus.seamExtensionFamily`), so that

`K_((s,t),x) = (φ ^ ⌊t⌋)^* cayleyPath J₀ J₁ (3 (t - ⌊t⌋) - 1)` at `x`

(`TauCeti.SmoothMappingTorus.seamFamily`). The seam extension of a collar-constant path is jointly
smooth and satisfies the seam identity, and by naturality of the Cayley path under pullback, on the
slab `k - 1/3 ≤ t ≤ k + 4/3` the family is the Cayley path from `J_k` to `J_(k + 1)`
(`TauCeti.SmoothMappingTorus.seamExtension_seamPath_of_mem_Icc`). The family is `σ`-compatible
everywhere and equals `J₀` for `|t| ≤ 1/3`.

The descended structure `TauCeti.SmoothMappingTorus.seamAlmostComplexStructure` on `X_φ` is
therefore smooth and compatible with `Ω`, sends `∂_s` to the suspension vector field `T = ∂_t`,
and restricts to `J₀` on the vertical tangent spaces of the fibres over times `t` with
`|t| ≤ 1/3`.

The construction depends smoothly on `J₀`. Let `K₀ p` be a family of `σ`-compatible structures
on `M` depending smoothly on a parameter `p` in a manifold `P`, in the sense that `(p, x) ↦ K₀ p x`
is a smooth section of the tangent endomorphism bundle along `P × M → M`. Then the vertical
families built from the `K₀ p` are jointly smooth in `(p, ((s, t), x))`
(`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family`), and the descended structures on
`X_φ` are jointly smooth in `(p, y)`
(`TauCeti.SmoothMappingTorus.contMDiff_seamAlmostComplexStructure_family`). For each `p` the
descended structure is the structure built from `K₀ p` alone, so it is compatible with `Ω`, has
block form and restricts to `K₀ p` near time zero. Neither compactness nor finite dimension of
`P` is needed. The endpoint `φ^* K₀ p` of each path is the pullback of the given family; no
separate endpoint family is chosen.

The symplectomorphism may vary with the parameter as well. For a family `Φ p` of
symplectomorphisms of `(M, σ)` the vertical families of `Φ p` built from `K₀ p` live on the same
space `(ℝ × ℝ) × M`, while their descents live on the different mapping tori of the `Φ p`. On the
slab `k - 1/3 < t < k + 4/3` the vertical family only involves the two structures
`(Φ p ^ k)^* K₀ p` and `(Φ p ^ (k + 1))^* K₀ p`, so it is jointly smooth there as soon as these
two families are (`TauCeti.SmoothMappingTorus.contMDiffOn_seamFamily_family`). For `k = 0` they
are `K₀ p` and the endpoint family `(Φ p)^* K₀ p`, so smoothness on this slab needs no smooth
dependence of `Φ p` on `p`. For each fixed `p` the seam identity determines the family at all
other times from this slab, but joint smoothness at all times requires every pullback
`(Φ p ^ k)^* K₀ p` to be jointly smooth
(`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff_seamStructure`). If `Φ p x`
and `(Φ p)⁻¹ x` are jointly smooth in `(p, x)`, then so are all the powers `Φ p ^ k`, the
pullbacks `(Φ p ^ k)^* K₀ p` are jointly smooth, and the vertical families are jointly smooth
for all times (`TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff`).

## Main definitions

* `TauCeti.SmoothMappingTorus.seamStructure hσ hJ₀ k`: the structure `(φ ^ k)^* J₀`.
* `TauCeti.SmoothMappingTorus.seamPath hσ hJ₀`: the Cayley collar path from `J₀` to `φ^* J₀`.
* `TauCeti.SmoothMappingTorus.seamFamily hσ hJ₀`: the vertical family `K`.
* `TauCeti.SmoothMappingTorus.seamAlmostComplexStructure hσ hJ₀`: the descended block structure
  on `(ℝ / ℤ) × Y_φ`.

## Main results

* `TauCeti.SmoothMappingTorus.contMDiff_seamFamily`: the vertical family is jointly smooth.
* `TauCeti.SmoothMappingTorus.mfderiv_symm_seamFamily`: the seam identity.
* `TauCeti.SmoothMappingTorus.compatible_seamFamily`: the family is `σ`-compatible.
* `TauCeti.SmoothMappingTorus.seamExtension_seamPath_of_mem_Icc`,
  `TauCeti.SmoothMappingTorus.pullback_zpow_seamPath`: on the slab `k - 1/3 ≤ t ≤ k + 4/3` the
  vertical family is the single Cayley path from `J_k` to `J_(k + 1)`.
* `TauCeti.SmoothMappingTorus.seamFamily_of_mem_Icc`,
  `TauCeti.SmoothMappingTorus.seamFamily_eq_of_mem_Icc`: the family is `J_k` on the collar of
  width `1/3` around the integer time `k`, and `J₀` around time `0`.
* `TauCeti.SmoothMappingTorus.seamAlmostComplexStructure_def`: the descended structure is
  `TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure` of the seam family.
* `TauCeti.SmoothMappingTorus.compatible_seamAlmostComplexStructure`: the descended structure is
  compatible with `Ω`.
* `TauCeti.SmoothMappingTorus.seamAlmostComplexStructure_mk`: in the coordinates `(s, t, x)` with
  `|t| ≤ 1/3`, it sends `a ∂_s + b ∂_t + v` to `-b ∂_s + a ∂_t + J₀ v`.
* `TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family`,
  `TauCeti.SmoothMappingTorus.contMDiff_seamAlmostComplexStructure_family`: for a smooth family
  of compatible structures `K₀ p`, the vertical families and the descended structures depend
  smoothly on the parameter `p`.
* `TauCeti.SmoothMappingTorus.contMDiffOn_seamFamily_family`: for a family of symplectomorphisms
  `Φ p`, the vertical families are jointly smooth on the slab `k - 1/3 < t < k + 4/3` when the
  structures `(Φ p ^ k)^* K₀ p` and `(Φ p ^ (k + 1))^* K₀ p` are.
* `TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff_seamStructure`,
  `TauCeti.SmoothMappingTorus.contMDiff_seamFamily_family_of_contMDiff`: they are jointly smooth
  everywhere when all the structures `(Φ p ^ k)^* K₀ p` are, in particular when `Φ p` and its
  inverse depend smoothly on `p`.
* `TauCeti.SmoothMappingTorus.seamStructure_pullback`,
  `TauCeti.SmoothMappingTorus.seamPath_eq_pullback`,
  `TauCeti.SmoothMappingTorus.mfderiv_seamFamily_of_semiconj`: for a diffeomorphism `e`
  conjugating `φ` to `ψ`, the construction from `e^* J₀'` for `φ` is the pullback along `e` of the
  construction from `J₀'` for `ψ`, so `de` intertwines the two vertical families.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 2.2 (the action `J ↦ φ^* J` of symplectomorphisms on compatible almost complex
  structures).
-/

public noncomputable section

open Bundle Function Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
  {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : σ.Compatible J₀)

/-! ### The structures `(φ ^ k)^* J₀` -/

variable (φ J₀) in
/-- The pullback `(φ ^ k)^* J₀` of `J₀` by the `k`-th power of the symplectomorphism `φ`. -/
def seamStructure (k : ℤ) : SmoothAlmostComplexStructure I M :=
  J₀.pullback (φ ^ k)

include hσ hJ₀ in
/-- Every structure `(φ ^ k)^* J₀` is compatible with `σ`. -/
theorem compatible_seamStructure (k : ℤ) :
    σ.Compatible (seamStructure φ J₀ k) := by
  have h := hJ₀.pullback (φ ^ k)
  rwa [SmoothForm.mpullback_zpow_eq_self hσ k] at h

/-- The structure `(φ ^ 0)^* J₀` is `J₀`. -/
@[simp]
theorem seamStructure_zero : seamStructure φ J₀ 0 = J₀ := by
  rw [seamStructure, zpow_zero, Diffeomorph.one_def,
    SmoothAlmostComplexStructure.pullback_refl]

/-- Consecutive structures differ by a pullback along `φ`: `J_(k + 1) = φ^* J_k`. -/
theorem seamStructure_add_one (k : ℤ) :
    seamStructure φ J₀ (k + 1) =
      (seamStructure φ J₀ k).pullback φ := by
  rw [seamStructure, seamStructure, zpow_add_one, Diffeomorph.mul_def,
    SmoothAlmostComplexStructure.pullback_trans]

/-- The structure `(φ ^ 1)^* J₀` is the pullback `φ^* J₀`, the endpoint of the first piece of the
vertical family. -/
@[simp]
theorem seamStructure_one : seamStructure φ J₀ 1 = J₀.pullback φ := by
  rw [seamStructure, zpow_one]

/-- Pulling `J_j = (φ ^ j)^* J₀` back by `φ ^ k` gives `J_(j + k)`. -/
theorem seamStructure_pullback_zpow (j k : ℤ) :
    (seamStructure φ J₀ j).pullback (φ ^ k) = seamStructure φ J₀ (j + k) := by
  rw [seamStructure, seamStructure, ← SmoothAlmostComplexStructure.pullback_mul, ← zpow_add]

/-! ### The Cayley collar path -/

/-- The Cayley collar path from `J₀` to `φ^* J₀`: the smooth Cayley path between them,
reparametrized to be constant for `t ≤ 1/3` and for `t ≥ 2/3`. -/
def seamPath (t : ℝ) : SmoothAlmostComplexStructure I M :=
  (compatible_seamStructure hσ hJ₀ 0).cayleyPath (compatible_seamStructure hσ hJ₀ 1).tames
    (3 * t - 1)

/-- On the collar `t ≤ 1/3` the Cayley collar path is `J₀`. -/
theorem seamPath_of_le {t : ℝ} (ht : t ≤ 1 / 3) : seamPath hσ hJ₀ t = J₀ := by
  rw [seamPath, SmoothTwoForm.Compatible.cayleyPath_of_nonpos _ _ (by linarith),
    seamStructure_zero]

/-- On the collar `t ≥ 2/3` the Cayley collar path is `φ^* J₀`. -/
theorem seamPath_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : seamPath hσ hJ₀ t = J₀.pullback φ := by
  rw [seamPath, SmoothTwoForm.Compatible.cayleyPath_of_one_le _ _ (by linarith),
    seamStructure_one]

/-- Every structure of the Cayley collar path is compatible with `σ`. -/
theorem compatible_seamPath (t : ℝ) : σ.Compatible (seamPath hσ hJ₀ t) :=
  (compatible_seamStructure hσ hJ₀ 0).compatible_cayleyPath (compatible_seamStructure hσ hJ₀ 1) _

/-- Pulling the Cayley collar path back by `φ ^ k` gives the Cayley path from `J_k` to
`J_(k + 1)`. -/
theorem pullback_zpow_seamPath (k : ℤ) (t : ℝ) :
    (seamPath hσ hJ₀ t).pullback (φ ^ k) =
      (compatible_seamStructure hσ hJ₀ k).cayleyPath
        (compatible_seamStructure hσ hJ₀ (k + 1)).tames (3 * t - 1) := by
  rw [seamPath, SmoothTwoForm.Compatible.pullback_cayleyPath]
  exact SmoothTwoForm.Compatible.cayleyPath_congr _ _ _ _
    (by rw [seamStructure_pullback_zpow, zero_add])
    (by rw [seamStructure_pullback_zpow, add_comm]) _

/-- On the slab `k - 1/3 ≤ t ≤ k + 4/3`, the seam extension of the Cayley collar path is the
pullback by `φ ^ k` of the path at time `t - k`: the neighbouring pieces agree with it on the
collars. -/
theorem seamExtension_seamPath_of_mem_Icc {k : ℤ} {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) - 1 / 3) (k + 4 / 3)) :
    seamExtension φ (seamPath hσ hJ₀) t = (seamPath hσ hJ₀ (t - k)).pullback (φ ^ k) := by
  have h0 : seamPath hσ hJ₀ 0 = J₀ := seamPath_of_le hσ hJ₀ (by norm_num)
  rcases lt_or_ge t k with hk | hk
  · exact seamExtension_eq_pullback_of_mem_Ico_sub_one ⟨by linarith [ht.1], hk⟩
      (by rw [h0, seamPath_of_le hσ hJ₀ (by linarith)])
      (by rw [h0, seamPath_of_ge hσ hJ₀ (by linarith [ht.1])])
  rcases lt_or_ge t (k + 1) with hk' | hk'
  · exact seamExtension_of_mem_Ico_intCast ⟨hk, hk'⟩
  · exact seamExtension_eq_pullback_of_mem_Ico_add_one ⟨hk', by linarith [ht.2]⟩
      (by rw [h0, seamPath_of_le hσ hJ₀ (by linarith [ht.2])])
      (by rw [h0, seamPath_of_ge hσ hJ₀ (by linarith)])

/-! ### The vertical family -/

/-- The seam-compatible vertical family on `(ℝ × ℝ) × M`: the vertical family of the seam
extension of the Cayley collar path from `J₀` to `φ^* J₀`. -/
def seamFamily (p : (ℝ × ℝ) × M) : AlmostComplexStructure (TangentSpace I p.2) :=
  seamExtensionFamily φ (seamPath hσ hJ₀) p

/-- The seam family is the vertical family of the seam extension of the Cayley collar path. -/
theorem seamFamily_eq_seamExtensionFamily :
    seamFamily hσ hJ₀ = seamExtensionFamily φ (seamPath hσ hJ₀) := (rfl)

/-- The vertical family applied to a tangent vector. -/
theorem seamFamily_apply (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    seamFamily hσ hJ₀ p v = seamExtension φ (seamPath hσ hJ₀) p.1.2 p.2 v :=
  seamExtensionFamily_apply p v

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {Φ : P → M ≃ₘ⟮I, I⟯ M} (hΦ : ∀ p, SmoothForm.mpullback (Φ p) (Φ p).contMDiff σ = σ)
  {K₀ : P → SmoothAlmostComplexStructure I M} (hK₀ : ∀ p, σ.Compatible (K₀ p))

/-- Let `Φ p` be a family of symplectomorphisms and `K₀ p` a family of compatible structures,
depending on a parameter `p` in a manifold `P`. If the structures `(Φ p ^ k)^* K₀ p` and
`(Φ p ^ (k + 1))^* K₀ p` are jointly smooth in `(p, x)`, then the seam-compatible vertical
families of `Φ p` built from the `K₀ p` are jointly smooth in `(p, ((s, t), x))` on the slab
`k - 1/3 < t < k + 4/3`. For `k = 0` these are the families `K₀ p` and of endpoints
`(Φ p)^* K₀ p`; no smooth dependence of `Φ p` on `p` is assumed. -/
theorem contMDiffOn_seamFamily_family (k : ℤ)
    (hk : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) k).toEndomorphism q.2)))
    (hk₁ : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) (k + 1)).toEndomorphism q.2))) :
    ContMDiffOn (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap))
      {q | q.2.1.2 ∈ Ioo ((k : ℝ) - 1 / 3) (k + 4 / 3)} := by
  -- On the slab, the family is a single Cayley path between the two given families, with
  -- parameter `(p, (s, t))`, which is jointly smooth.
  have hc : ContMDiff (IP.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) ∞
      (fun r : P × (ℝ × ℝ) ↦ 3 * (r.2.2 - k) - 1) :=
    (ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞
      (fun r : ℝ × ℝ ↦ 3 * (r.2 - k) - 1))).comp contMDiff_snd
  have hreassoc : ContMDiff ((IP.prod 𝓘(ℝ, ℝ × ℝ)).prod I) (IP.prod I) ∞
      (fun r : (P × (ℝ × ℝ)) × M ↦ (r.1.1, r.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hpath := (SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (K₀ := fun r : P × (ℝ × ℝ) ↦ seamStructure (Φ r.1) (K₀ r.1) k)
    (K₁ := fun r : P × (ℝ × ℝ) ↦ seamStructure (Φ r.1) (K₀ r.1) (k + 1))
    (fun r ↦ compatible_seamStructure (hΦ r.1) (hK₀ r.1) k)
    (fun r ↦ (compatible_seamStructure (hΦ r.1) (hK₀ r.1) (k + 1)).tames)
    (hk.comp hreassoc) (hk₁.comp hreassoc) hc).comp
      (((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)) :
        ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) ((IP.prod 𝓘(ℝ, ℝ × ℝ)).prod I) ∞
          (fun q : P × ((ℝ × ℝ) × M) ↦ ((q.1, q.2.1), q.2.2)))
  have hopen : IsOpen {q : P × ((ℝ × ℝ) × M) | q.2.1.2 ∈ Ioo ((k : ℝ) - 1 / 3) (k + 4 / 3)} :=
    isOpen_Ioo.preimage (by fun_prop)
  refine fun q₀ hq₀ ↦ ((hpath q₀).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hopen.mem_nhds hq₀] with q hq
  rw [seamFamily_eq_seamExtensionFamily, toContinuousLinearMap_seamExtensionFamily,
    seamExtension_seamPath_of_mem_Icc (hΦ q.1) (hK₀ q.1) (Ioo_subset_Icc_self hq),
    pullback_zpow_seamPath]
  simp only [Function.comp_apply]

/-- Let `Φ p` be a family of symplectomorphisms and `K₀ p` a family of compatible structures,
depending on a parameter `p` in a manifold `P`. If all the structures `(Φ p ^ k)^* K₀ p` are
jointly smooth in `(p, x)`, then the seam-compatible vertical families of `Φ p` built from the
`K₀ p` are jointly smooth in `(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family_of_contMDiff_seamStructure
    (hs : ∀ k : ℤ, ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((seamStructure (Φ q.1) (K₀ q.1) k).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap)) := by
  -- The Cayley collar paths are constant on the collars, and their pullbacks by `Φ p ^ k` are
  -- the Cayley paths from `(Φ p ^ k)^* K₀ p` to `(Φ p ^ (k + 1))^* K₀ p`, which are smooth.
  refine contMDiff_seamExtensionFamily_family_of_contMDiff_pullback
    (γ := fun p ↦ seamPath (hΦ p) (hK₀ p)) (fun p ↦ ?_) (fun p ↦ ?_) fun k ↦ ?_
  · filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds
      (show (p, (0 : ℝ)).2 ∈ Iio (1 / 3 : ℝ) by norm_num)] with q hq
    rw [seamPath_of_le _ _ (le_of_lt hq), seamPath_of_le _ _ (by norm_num)]
  · filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds
      (show (p, (1 : ℝ)).2 ∈ Ioi (2 / 3 : ℝ) by norm_num)] with q hq
    rw [seamPath_of_ge _ _ (le_of_lt hq), seamPath_of_le _ _ (by norm_num)]
  have hreassoc : ContMDiff ((IP.prod 𝓘(ℝ)).prod I) (IP.prod I) ∞
      (fun r : (P × ℝ) × M ↦ (r.1.1, r.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  refine (SmoothTwoForm.Compatible.contMDiff_cayleyPath_family
    (K₀ := fun r : P × ℝ ↦ seamStructure (Φ r.1) (K₀ r.1) k)
    (K₁ := fun r : P × ℝ ↦ seamStructure (Φ r.1) (K₀ r.1) (k + 1))
    (fun r ↦ compatible_seamStructure (hΦ r.1) (hK₀ r.1) k)
    (fun r ↦ (compatible_seamStructure (hΦ r.1) (hK₀ r.1) (k + 1)).tames)
    ((hs k).comp hreassoc) ((hs (k + 1)).comp hreassoc)
    ((ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ ↦ 3 * t - 1))).comp
      contMDiff_snd)).congr fun q ↦ ?_
  rw [pullback_zpow_seamPath, Function.comp_apply]

/-- For a family `K₀ p` of `σ`-compatible structures depending smoothly on a parameter `p` in a
manifold `P`, the seam-compatible vertical families built from the `K₀ p` depend smoothly on
`(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily hσ (hK₀ q.1) q.2).toLinearMap)) :=
  -- This is the case of the constant family `Φ p = φ`, for which the structures
  -- `(φ ^ k)^* K₀ p` depend smoothly on `p` when `K₀ p` does.
  contMDiff_seamFamily_family_of_contMDiff_seamStructure (Φ := fun _ ↦ φ) (fun _ ↦ hσ) hK₀
    fun k ↦ SmoothAlmostComplexStructure.contMDiff_pullback_family (φ ^ k) hs

/-- Let `Φ p` be a family of symplectomorphisms of `(M, σ)` and `K₀ p` a family of compatible
structures, depending on a parameter `p` in a manifold `P`. If `Φ p x`, `(Φ p)⁻¹ x` and `K₀ p x`
are jointly smooth in `(p, x)`, then the seam-compatible vertical families of `Φ p` built from the
`K₀ p` are jointly smooth in `(p, ((s, t), x))`. -/
theorem contMDiff_seamFamily_family_of_contMDiff [IsManifold IP ∞ P]
    (hΦs : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ Φ q.1 q.2)
    (hΦs' : ContMDiff (IP.prod I) I ∞ fun q : P × M ↦ (Φ q.1).symm q.2)
    (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((K₀ q.1).toEndomorphism q.2))) :
    ContMDiff (IP.prod (𝓘(ℝ, ℝ × ℝ).prod I)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × ((ℝ × ℝ) × M) ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2.2
        (LinearMap.toContinuousLinearMap (seamFamily (hΦ q.1) (hK₀ q.1) q.2).toLinearMap)) := by
  -- The powers `Φ p ^ k` and their inverses `Φ p ^ (-k)` are jointly smooth families of
  -- diffeomorphisms, so the pullbacks `(Φ p ^ k)^* K₀ p` are jointly smooth.
  refine contMDiff_seamFamily_family_of_contMDiff_seamStructure hΦ hK₀ fun k ↦ ?_
  refine SmoothAlmostComplexStructure.contMDiff_pullback_family_of_contMDiff
    (h := fun p ↦ Φ p ^ k) (Diffeomorph.contMDiff_zpow_apply hΦs hΦs' k) ?_ hs
  simpa only [zpow_neg, Diffeomorph.inv_apply] using
    Diffeomorph.contMDiff_zpow_apply hΦs hΦs' (-k)

end Family

/-- The vertical family is jointly smooth in `((s, t), x)`. -/
theorem contMDiff_seamFamily :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 (LinearMap.toContinuousLinearMap (seamFamily hσ hJ₀ p).toLinearMap)) :=
  -- This is the case of the constant family, with parameter in `M` itself.
  (contMDiff_seamFamily_family hσ (IP := I) (K₀ := fun _ : M ↦ J₀) (fun _ ↦ hJ₀)
    (J₀.toEndomorphism.contMDiff.comp contMDiff_snd)).comp (contMDiff_snd.prodMk contMDiff_id)

/-- The vertical family is periodic in `s`. -/
theorem seamFamily_add_fst (p : (ℝ × ℝ) × M) :
    seamFamily hσ hJ₀ (p.1 + (1, 0), p.2) = seamFamily hσ hJ₀ p :=
  seamExtensionFamily_add_fst p

/-- The seam identity `dφ⁻¹ ∘ K_((s, t), x) = K_((s, t + 1), φ⁻¹ x) ∘ dφ⁻¹`. -/
theorem mfderiv_symm_seamFamily (p : (ℝ × ℝ) × M) (v : TangentSpace I p.2) :
    mfderiv I I φ.symm p.2 (seamFamily hσ hJ₀ p v) =
      seamFamily hσ hJ₀ (p.1 + (0, 1), φ.symm p.2) (mfderiv I I φ.symm p.2 v) :=
  mfderiv_symm_seamExtensionFamily p v

/-- Every member of the vertical family is compatible with `σ`. -/
theorem compatible_seamFamily (hσn : σ.IsNondegenerate) (p : (ℝ × ℝ) × M) :
    (hσn.symplecticFormAt p.2).Compatible (seamFamily hσ hJ₀ p) :=
  compatible_seamExtensionFamily hσ (fun t _ ↦ compatible_seamPath hσ hJ₀ t) hσn p

/-- On the collar of width `1/3` around the integer time `k`, the vertical family is
`J_k = (φ ^ k)^* J₀`. -/
theorem seamFamily_of_mem_Icc {k : ℤ} {s t : ℝ} (ht : t ∈ Icc ((k : ℝ) - 1 / 3) (k + 1 / 3))
    (x : M) :
    seamFamily hσ hJ₀ ((s, t), x) =
      (seamStructure φ J₀ k).almostComplexStructureAt x := by
  rw [seamFamily_eq_seamExtensionFamily, seamExtensionFamily_def,
    seamExtension_seamPath_of_mem_Icc hσ hJ₀ ⟨ht.1, by linarith [ht.2]⟩,
    seamPath_of_le hσ hJ₀ (by linarith [ht.2]), seamStructure]

/-- Around time zero, for `|t| ≤ 1/3`, the vertical family is `J₀`. -/
theorem seamFamily_eq_of_mem_Icc {s t : ℝ} (ht : t ∈ Icc (-(1 / 3) : ℝ) (1 / 3)) (x : M) :
    seamFamily hσ hJ₀ ((s, t), x) = J₀.almostComplexStructureAt x := by
  rw [seamFamily_of_mem_Icc hσ hJ₀ (k := 0) (by simpa using ht), seamStructure_zero]

/-! ### Conjugacies -/

section Conjugacy

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {ψ : N ≃ₘ⟮I', I'⟯ N}
  {τ : SmoothTwoForm I' N} (hτ : SmoothForm.mpullback ψ ψ.contMDiff τ = τ)
  {J₀' : SmoothAlmostComplexStructure I' N} (hJ₀' : τ.Compatible J₀')
  (e : M ≃ₘ⟮I, I'⟯ N) (h : Semiconj e φ ψ)

include h in
/-- For a conjugacy `e` from `φ` to `ψ`, the structures `(φ ^ k)^* (e^* J₀')` are the pullbacks
along `e` of the structures `(ψ ^ k)^* J₀'`. -/
theorem seamStructure_pullback (k : ℤ) :
    seamStructure φ (J₀'.pullback e) k = (seamStructure ψ J₀' k).pullback e := by
  have htrans : (φ ^ k).trans e = e.trans (ψ ^ k) :=
    Diffeomorph.ext fun x ↦ by simp [h.diffeomorph_zpow_right k x]
  rw [seamStructure, seamStructure, ← SmoothAlmostComplexStructure.pullback_trans,
    ← SmoothAlmostComplexStructure.pullback_trans, htrans]

include h in
/-- For a conjugacy `e` from `φ` to `ψ` pulling `J₀'` back to `J₀`, the Cayley collar path of
`(φ, J₀)` is the pullback along `e` of the Cayley collar path of `(ψ, J₀')`. The two-forms need
not be related: the Cayley path only depends on its endpoints. -/
theorem seamPath_eq_pullback (heJ : J₀'.pullback e = J₀) (t : ℝ) :
    seamPath hσ hJ₀ t = (seamPath hτ hJ₀' t).pullback e := by
  subst heJ
  rw [seamPath, seamPath, SmoothTwoForm.Compatible.pullback_cayleyPath]
  exact SmoothTwoForm.Compatible.cayleyPath_congr _ _ _ _ (seamStructure_pullback e h 0)
    (seamStructure_pullback e h 1) _

include h in
/-- For a conjugacy `e` from `φ` to `ψ` pulling `J₀'` back to `J₀`, the differentials of `e`
intertwine the seam family of `(φ, J₀)` with the seam family of `(ψ, J₀')`. -/
theorem mfderiv_seamFamily_of_semiconj (heJ : J₀'.pullback e = J₀) (p : (ℝ × ℝ) × M)
    (v : TangentSpace I p.2) :
    mfderiv I I' e p.2 (seamFamily hσ hJ₀ p v) =
      seamFamily hτ hJ₀' (p.1, e p.2) (mfderiv I I' e p.2 v) :=
  mfderiv_seamExtensionFamily_of_semiconj e h
    (fun t _ ↦ seamPath_eq_pullback hσ hJ₀ hτ hJ₀' e h heJ t) p v

end Conjugacy

/-! ### The descended structure -/

variable [T2Space M] [LocallyCompactSpace M]

/-- The block almost complex structure on `(ℝ / ℤ) × Y_φ` descended from the seam-compatible
vertical family built from `J₀`. It sends `∂_s` to the suspension vector field `T` and restricts
to `J₀` on the vertical tangent spaces over the times `t` with `|t| ≤ 1/3`. -/
def seamAlmostComplexStructure :
    SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
      (UnitAddCircle × SmoothMappingTorus φ) :=
  suspensionAlmostComplexStructure φ (contMDiff_seamFamily hσ hJ₀) (seamFamily_add_fst hσ hJ₀)
    (mfderiv_symm_seamFamily hσ hJ₀)

/-- The seam structure is the block structure descended from the seam family. -/
theorem seamAlmostComplexStructure_def :
    seamAlmostComplexStructure hσ hJ₀ = suspensionAlmostComplexStructure φ
      (contMDiff_seamFamily hσ hJ₀) (seamFamily_add_fst hσ hJ₀)
      (mfderiv_symm_seamFamily hσ hJ₀) := by
  rw [seamAlmostComplexStructure]

/-- In the coordinates `(s, t, x)`, the descended structure sends `a ∂_s + b ∂_t + v` at
`([s], [t, x])` to `-b ∂_s + a ∂_t + K_((s, t), x) v`. -/
theorem seamAlmostComplexStructure_mk_apply (s t : ℝ) (x : M) (a b : ℝ) (v : TangentSpace I x) :
    seamAlmostComplexStructure hσ hJ₀ ((s : UnitAddCircle), mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
      (Manifold.tangentSpaceProdEquiv _).symm
        (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, seamFamily hσ hJ₀ ((s, t), x) v))) :=
  suspensionAlmostComplexStructure_mk φ _ _ _ s t x a b v

/-- On the fibres over the times `t` with `|t| ≤ 1/3`, in the coordinates `(s, t, x)`, the
descended structure sends `a ∂_s + b ∂_t + v` to `-b ∂_s + a ∂_t + J₀ v`. -/
theorem seamAlmostComplexStructure_mk {s t : ℝ} (ht : t ∈ Icc (-(1 / 3) : ℝ) (1 / 3)) (x : M)
    (a b : ℝ) (v : TangentSpace I x) :
    seamAlmostComplexStructure hσ hJ₀ ((s : UnitAddCircle), mk φ t x)
        ((Manifold.tangentSpaceProdEquiv _).symm
          (a, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
            ((Manifold.tangentSpaceProdEquiv (t, x)).symm (b, v)))) =
      (Manifold.tangentSpaceProdEquiv _).symm
        (-b, mfderiv (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) (uncurry (mk φ)) (t, x)
          ((Manifold.tangentSpaceProdEquiv (t, x)).symm (a, J₀ x v))) := by
  rw [seamAlmostComplexStructure_mk_apply, seamFamily_eq_of_mem_Icc hσ hJ₀ ht,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

/-- The descended structure sends `∂_s` to the suspension vector field `T` at every point. -/
theorem seamAlmostComplexStructure_apply_symm_one_zero
    (y : UnitAddCircle × SmoothMappingTorus φ) :
    seamAlmostComplexStructure hσ hJ₀ y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2) :=
  suspensionAlmostComplexStructure_apply_symm_one_zero φ _ _ _ y

/-- The descended structure is compatible with the suspension form `Ω = ds ∧ dt + σ_v`. -/
theorem compatible_seamAlmostComplexStructure :
    (suspensionForm φ σ hσ).Compatible (seamAlmostComplexStructure hσ hJ₀) :=
  compatible_suspensionAlmostComplexStructure φ _ _ _ hJ₀.isNondegenerate
    (compatible_seamFamily hσ hJ₀ hJ₀.isNondegenerate)

section Family

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {K₀ : P → SmoothAlmostComplexStructure I M} (hK₀ : ∀ p, σ.Compatible (K₀ p))
  (hs : ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
      ((K₀ q.1).toEndomorphism q.2)))

include hs in
/-- For a family `K₀ p` of `σ`-compatible structures depending smoothly on a parameter `p` in a
manifold `P`, the compatible block structures on `(ℝ / ℤ) × Y_φ` built from the `K₀ p` depend
smoothly on the parameter: `(p, y) ↦ (J_p)_y` is a smooth section of the tangent endomorphism
bundle along the projection `P × ((ℝ / ℤ) × Y_φ) → (ℝ / ℤ) × Y_φ`. -/
theorem contMDiff_seamAlmostComplexStructure_family :
    ContMDiff (IP.prod (𝓘(ℝ).prod (𝓘(ℝ).prod I)))
      ((𝓘(ℝ).prod (𝓘(ℝ).prod I)).prod 𝓘(ℝ, (ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))) ∞
      (fun r : P × (UnitAddCircle × SmoothMappingTorus φ) ↦
        TotalSpace.mk' ((ℝ × (ℝ × E)) →L[ℝ] ℝ × (ℝ × E))
          (E := fun y : UnitAddCircle × SmoothMappingTorus φ ↦
            TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y →L[ℝ]
              TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y) r.2
          ((seamAlmostComplexStructure hσ (hK₀ r.1)).toEndomorphism r.2)) :=
  contMDiff_suspensionAlmostComplexStructure_family φ
    (K := fun p ↦ seamFamily hσ (hK₀ p)) (contMDiff_seamFamily_family hσ hK₀ hs)
    (fun p ↦ seamFamily_add_fst hσ (hK₀ p)) (fun p ↦ mfderiv_symm_seamFamily hσ (hK₀ p))

end Family

end TauCeti.SmoothMappingTorus
