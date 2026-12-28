/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Boundary.OutwardFirst
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Division
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Coordinate
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Real.Monotone
import TauCeti.Topology.Homeomorph.Action

/-!
# The sign at a corner

Let `W` be an oriented manifold in which two faces meet along a corner `A × B × V`. The first face
is `P × V` and the second `A × Q`, where `P` and `Q` are compact spaces with collared boundaries and
oriented interiors, `A × B` is an open part of `∂P`, and `B × V` an open part of `∂Q`; the manifolds
`A`, `B` and `V` are oriented, and `V` is nonempty. Suppose that on the interior of each face the
orientation of `W` is the product orientation, and that on `B × V` the boundary orientation of `Q`
is the product orientation. Then on `A × B` the product orientation is `(-1) ^ (p + 1)` times the
boundary orientation of `P`, where `p` is the dimension of `A`
(`localHomologyMap_localHomologyPointCross_eq_neg_one_pow_smul_boundary`, in the namespace
`TauCeti.HomologicalOrientation`).

The typical `W` is the boundary of a manifold with corners `U`. The two faces of `∂U` then induce
opposite orientations on their common corner, which is `∂² = 0` for local orientations. This is the
source of the signs in the boundary formulas of compactified moduli spaces: from the relations on
the faces of `U` it gives those on the faces of `P`.

**The proof.** The collars of `∂P` and `∂Q` glue along the corner to a map
`Φ : ℝ × ((A × B) × V) → W`, whose positive half runs into the first face and whose negative half
runs into the second. It is continuous and injective, hence an open embedding by invariance of
domain. The orientation of `W`, read through `Φ`, is the product of the positive orientation of `ℝ`
with one class `κ` of the corner
(`TauCeti.HomologicalOrientation.exists_forall_eq_localHomologyPointCross_right`). In a collar an
orientation is the product of the orientation of the depth with the boundary orientation
(`TauCeti.HomologicalOrientation.localHomologyMap_coe_apply_eq_crossLeft_boundary`). On the positive
side the depth increases with the coordinate of `ℝ`, so `κ` is the product of the boundary
orientation of `P` with the orientation of `V`. On the negative side the depth decreases, which
gives a sign `-1`, and moving it past `A` gives `(-1) ^ p`; so `κ` is `(-1) ^ (p + 1)` times the
product of the orientations of `A`, `B` and `V`. The orientation of `V` cancels.

## Main results

* `localHomologyMap_localHomologyPointCross_eq_neg_one_pow_smul_boundary`, in the namespace
  `TauCeti.HomologicalOrientation`: the sign at a corner.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §5.2, relation (5.11), the
  orientation relation on the faces of the trajectory spaces.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.3 (orientations) and
  Section 3.B (the cross product and its boundary formula).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology

namespace TauCeti

/-- Pushing `ρ × c_* θ` forward along `l` is pushing `ρ × θ` forward along `l ∘ (id × c)`. -/
private lemma localHomologyMap_localHomologyPointCross_localHomologyMap {S K Z N : Type}
    [TopologicalSpace S] [TopologicalSpace K] [TopologicalSpace Z] [TopologicalSpace N]
    {l : C(S × Z, N)} {c : C(K, Z)} (hc : Function.Injective c) {s : S} {k : K} {t m n : ℕ}
    (htm : t + m = n)
    (ρ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) t)
    (θ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({k} : Set K) m)
    (hc' : c ⁻¹' {c k} ⊆ {k}) (hl' : l ⁻¹' {l (s, c k)} ⊆ {(s, c k)})
    (h : l.comp ((ContinuousMap.id S).prodMap c) ⁻¹' {l (s, c k)} ⊆ {(s, k)}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) l hl' n
        (localHomologyPointCross htm ρ
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c hc' m θ)) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (l.comp ((ContinuousMap.id S).prodMap c)) h n
        (localHomologyPointCross htm ρ θ) := by
  have h₁ : (ContinuousMap.id S).prodMap c ⁻¹' {(s, c k)} ⊆ {(s, k)} :=
    fun _ hw ↦ (Function.injective_id.prodMap hc) hw
  rw [← localHomologyMap_id_prodMap_localHomologyPointCross c hc' h₁,
    localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₁ hl' h]

/-- A product with a factor carried along injective maps, in the first of two iterated products. -/
private lemma localHomologyMap_iterate_left {S K Z N V W : Type} [TopologicalSpace S]
    [TopologicalSpace K] [TopologicalSpace Z] [TopologicalSpace N] [TopologicalSpace V]
    [TopologicalSpace W] {g : C(N × V, W)} {l : C(S × Z, N)} {c : C(K, Z)}
    (hl : Function.Injective l) (hc : Function.Injective c)
    {s : S} {k : K} {v : V} {t m r n e d : ℕ} (htm : t + m = n) (hnr : n + r = d) (hmr : m + r = e)
    (hte : t + e = d)
    (ρ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) t)
    (θ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({k} : Set K) m)
    (γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({v} : Set V) r)
    (hc' : c ⁻¹' {c k} ⊆ {k}) (hl' : l ⁻¹' {l (s, c k)} ⊆ {(s, c k)})
    (hg' : g ⁻¹' {g (l (s, c k), v)} ⊆ {(l (s, c k), v)})
    {u : C(S × (K × V), W)} (hu : ∀ s k v, u (s, (k, v)) = g (l (s, c k), v))
    (h : u ⁻¹' {g (l (s, c k), v)} ⊆ {(s, (k, v))}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg' d (localHomologyPointCross hnr
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) l hl' n (localHomologyPointCross htm ρ
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c hc' m θ))) γ) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) u h d
        (localHomologyPointCross hte ρ (localHomologyPointCross hmr θ γ)) := by
  have hi : Function.Injective (l.comp ((ContinuousMap.id S).prodMap c)) :=
    hl.comp (Function.injective_id.prodMap hc)
  have h₂ : l.comp ((ContinuousMap.id S).prodMap c) ⁻¹' {l (s, c k)} ⊆ {(s, k)} :=
    fun _ hw ↦ hi hw
  have h₃ : (l.comp ((ContinuousMap.id S).prodMap c)).prodMap (.id V) ⁻¹' {(l (s, c k), v)} ⊆
      {((s, k), v)} := fun _ hw ↦ (hi.prodMap Function.injective_id) hw
  have h₄ : (Homeomorph.prodAssoc S K V).symm.toContinuousMap ⁻¹' {((s, k), v)} ⊆
      {(s, (k, v))} := Homeomorph.preimage_singleton_subset_of_apply_eq rfl
  have h₅ : ((l.comp ((ContinuousMap.id S).prodMap c)).prodMap (.id V)).comp
      (Homeomorph.prodAssoc S K V).symm.toContinuousMap ⁻¹' {(l (s, c k), v)} ⊆
      {(s, (k, v))} := fun _ hw ↦ h₄ (h₃ hw)
  rw [localHomologyMap_localHomologyPointCross_localHomologyMap hc htm ρ θ hc' hl' h₂,
    ← localHomologyMap_prodMap_id_localHomologyPointCross _ h₂ h₃,
    ← localHomologyMap_prodAssoc_symm_localHomologyPointCross htm hnr hmr hte _ _ _ h₄,
    localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₄ h₃ h₅,
    localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ (hu _ _ _).symm) h₅ hg' h]

/-- A product with a factor carried along injective maps, in the second of two iterated
products. -/
private lemma localHomologyMap_iterate_right {A S K Z N W : Type} [TopologicalSpace A]
    [TopologicalSpace S] [TopologicalSpace K] [TopologicalSpace Z] [TopologicalSpace N]
    [TopologicalSpace W] {g : C(A × N, W)} {l : C(S × Z, N)} {c : C(K, Z)}
    (hl : Function.Injective l) (hc : Function.Injective c)
    {a : A} {s : S} {k : K} {p t m n d : ℕ} (htm : t + m = n) (hpn : p + n = d)
    (α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set A) p)
    (ρ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) t)
    (θ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({k} : Set K) m)
    (hc' : c ⁻¹' {c k} ⊆ {k}) (hl' : l ⁻¹' {l (s, c k)} ⊆ {(s, c k)})
    (hg' : g ⁻¹' {g (a, l (s, c k))} ⊆ {(a, l (s, c k))})
    {u : C(A × (S × K), W)} (hu : ∀ a s k, u (a, (s, k)) = g (a, l (s, c k)))
    (h : u ⁻¹' {g (a, l (s, c k))} ⊆ {(a, (s, k))}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) g hg' d (localHomologyPointCross hpn α
        (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) l hl' n (localHomologyPointCross htm ρ
          (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) c hc' m θ)))) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) u h d
        (localHomologyPointCross hpn α (localHomologyPointCross htm ρ θ)) := by
  have hi : Function.Injective (l.comp ((ContinuousMap.id S).prodMap c)) :=
    hl.comp (Function.injective_id.prodMap hc)
  have h₂ : l.comp ((ContinuousMap.id S).prodMap c) ⁻¹' {l (s, c k)} ⊆ {(s, k)} :=
    fun _ hw ↦ hi hw
  have h₃ : (ContinuousMap.id A).prodMap (l.comp ((ContinuousMap.id S).prodMap c)) ⁻¹'
      {(a, l (s, c k))} ⊆ {(a, (s, k))} := fun _ hw ↦ (Function.injective_id.prodMap hi) hw
  rw [localHomologyMap_localHomologyPointCross_localHomologyMap hc htm ρ θ hc' hl' h₂,
    ← localHomologyMap_id_prodMap_localHomologyPointCross _ h₂ h₃,
    localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ (hu _ _ _).symm) h₃ hg' h]

/-! ### Moving a factor past two others -/

section Shuffle

variable {A B V S K : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace V]
  [TopologicalSpace S] [TopologicalSpace K]

/-- The homeomorphism `A × (S × K) → S × (A × K)`. -/
private def leftComm : C(A × (S × K), S × (A × K)) where
  toFun w := (w.2.1, (w.1, w.2.2))
  continuous_toFun := by fun_prop

/-- The homeomorphism `A × (S × (B × V)) → S × ((A × B) × V)`. -/
private def shuffle : C(A × (S × (B × V)), S × ((A × B) × V)) where
  toFun w := (w.2.1, ((w.1, w.2.2.1), w.2.2.2))
  continuous_toFun := by fun_prop

@[simp]
private lemma leftComm_apply (w : A × (S × K)) : leftComm w = (w.2.1, (w.1, w.2.2)) :=
  rfl

@[simp]
private lemma shuffle_apply (w : A × (S × (B × V))) :
    shuffle w = (w.2.1, ((w.1, w.2.2.1), w.2.2.2)) :=
  rfl

private lemma injective_leftComm : Function.Injective (leftComm : A × (S × K) → _) := by
  rintro ⟨a, s, k⟩ ⟨a', s', k'⟩ h
  simp only [leftComm_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

private lemma injective_shuffle : Function.Injective (shuffle : A × (S × (B × V)) → _) := by
  rintro ⟨a, s, b, v⟩ ⟨a', s', b', v'⟩ h
  simp only [shuffle_apply, Prod.mk.injEq] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
  rfl

variable [T2Space A] [T2Space S] {EA ES : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [ChartedSpace EA A]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES] [ChartedSpace ES S]
  {p q r t m n e e' d : ℕ} {a : A} {b : B} {v : V} {s : S} {k : K}

/-- Moving the second factor to the front multiplies a product by the sign of the degrees. -/
private lemma localHomologyMap_leftComm (hEA : finrank ℝ EA = p) (hES : finrank ℝ ES = t)
    (hte : t + e = d) (htn : t + n = e') (hd : p + e' = d) (hpn : p + n = e)
    (α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set A) p)
    (ρ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) t)
    (κ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({k} : Set K) n)
    (h : leftComm ⁻¹' {(s, (a, k))} ⊆ {(a, (s, k))}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) leftComm h d
        (localHomologyPointCross hd α (localHomologyPointCross htn ρ κ)) =
      ((-1 : ℤ) ^ (p * t)) • localHomologyPointCross hte ρ (localHomologyPointCross hpn α κ) := by
  have h₁ : (Homeomorph.prodAssoc A S K).symm.toContinuousMap ⁻¹' {((a, s), k)} ⊆
      {(a, (s, k))} := Homeomorph.preimage_singleton_subset_of_apply_eq rfl
  have h₂ : (ContinuousMap.prodSwap : C(A × S, S × A)).prodMap (.id K) ⁻¹'
      {((s, a), k)} ⊆ {((a, s), k)} :=
    fun w hw ↦ (Prod.swap_injective.prodMap Function.injective_id) hw
  have h₃ : (Homeomorph.prodAssoc S A K).toContinuousMap ⁻¹' {(s, (a, k))} ⊆
      {((s, a), k)} := Homeomorph.preimage_singleton_subset_of_apply_eq rfl
  have hpt : p + t + n = d := by omega
  have e₁ := localHomologyMap_prodAssoc_symm_localHomologyPointCross rfl hpt htn hd α ρ κ h₁
  have e₂ := localHomologyMap_prodMap_id_localHomologyPointCross (y := k) ContinuousMap.prodSwap
    (preimage_prodSwap_singleton a s).subset h₂ hpt (localHomologyPointCross rfl α ρ) κ
  rw [localHomologyMap_prodSwap_localHomologyPointCross hEA hES rfl (Nat.add_comm t p),
    localHomologyPointCross_zsmul_left] at e₂
  have e₃ := localHomologyMap_prodAssoc_localHomologyPointCross (Nat.add_comm t p) hpt hpn hte
    ρ α κ h₃
  have h₁₂ : ((ContinuousMap.prodSwap : C(A × S, S × A)).prodMap (.id K)).comp
      (Homeomorph.prodAssoc A S K).symm.toContinuousMap ⁻¹' {((s, a), k)} ⊆
      {(a, (s, k))} := fun w hw ↦ h₁ (h₂ hw)
  rw [← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₁₂ h₃ h,
    ← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₁ h₂ h₁₂, e₁, e₂, map_zsmul, e₃]

/-- Moving the second factor to the front, in an iterated product. -/
private lemma localHomologyMap_shuffle (hEA : finrank ℝ EA = p) (hES : finrank ℝ ES = t)
    (hm : p + q = m) (hn : q + r = n) (hmr : m + r = e) (hte : t + e = d) (htn : t + n = e')
    (hd : p + e' = d)
    (α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set A) p)
    (β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({b} : Set B) q)
    (γ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({v} : Set V) r)
    (ρ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) t)
    (h : shuffle ⁻¹' {(s, ((a, b), v))} ⊆ {(a, (s, (b, v)))}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) shuffle h d
        (localHomologyPointCross hd α
          (localHomologyPointCross htn ρ (localHomologyPointCross hn β γ))) =
      ((-1 : ℤ) ^ (p * t)) • localHomologyPointCross hte ρ
        (localHomologyPointCross hmr (localHomologyPointCross hm α β) γ) := by
  have hpn : p + n = e := by omega
  have h₁ : leftComm ⁻¹' {(s, (a, (b, v)))} ⊆ {(a, (s, (b, v)))} :=
    fun _ hw ↦ injective_leftComm hw
  have h₂ : (Homeomorph.prodAssoc A B V).symm.toContinuousMap ⁻¹' {((a, b), v)} ⊆
      {(a, (b, v))} := Homeomorph.preimage_singleton_subset_of_apply_eq rfl
  have h₃ : (ContinuousMap.id S).prodMap (Homeomorph.prodAssoc A B V).symm.toContinuousMap ⁻¹'
      {(s, ((a, b), v))} ⊆ {(s, (a, (b, v)))} :=
    fun w hw ↦ (Function.injective_id.prodMap (Homeomorph.prodAssoc A B V).symm.injective) hw
  have e₁ := localHomologyMap_leftComm hEA hES hte htn hd hpn α ρ
    (localHomologyPointCross hn β γ) h₁
  have e₂ := localHomologyMap_id_prodMap_localHomologyPointCross
    (Homeomorph.prodAssoc A B V).symm.toContinuousMap h₂ h₃ hte ρ
    (localHomologyPointCross hpn α (localHomologyPointCross hn β γ))
  rw [localHomologyMap_prodAssoc_symm_localHomologyPointCross hm hmr hn hpn] at e₂
  rw [← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₁ h₃ h, e₁, map_zsmul, e₂]

end Shuffle

/-! ### The sign -/

section Line

variable {V W EV EW : Type} [TopologicalSpace V] [TopologicalSpace W] [T2Space V] [T2Space W]
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [ChartedSpace EV V]
  [NormedAddCommGroup EW] [NormedSpace ℝ EW] [FiniteDimensional ℝ EW] [ChartedSpace EW W]
  {e d : ℕ}

/-- Along a chart `Φ` of `W` on `ℝ × V`, the local orientations of an orientation of `W` at the
points `Φ (s, v)` are the products of the positive orientation of `ℝ` with one class of `V`. -/
private lemma exists_forall_eq_of_eq_localHomologyMap (hEV : finrank ℝ EV = e)
    (hEW : finrank ℝ EW = d) (hte : 1 + e = d) (ω : HomologicalOrientation W EW d)
    {Φ : C(ℝ × V, W)} (hΦ : IsOpenEmbedding Φ) (v : V) :
    ∃ κ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({v} : Set V) e,
      ∀ (s : ℝ) (h : Φ ⁻¹' {Φ (s, v)} ⊆ {(s, v)}) κ',
        (ω (Φ (s, v))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ h d
          (localHomologyPointCross hte (realLocalOrientation s).val κ') → κ = κ' := by
  let : ChartedSpace (ℝ × EV) (ℝ × V) := prodChartedSpace ℝ ℝ EV V
  let : ChartedSpace EW (ℝ × V) := ChartedSpace.ofFinrankEq (𝕜 := ℝ) (E := ℝ × EV) (E' := EW) _
    (by rw [finrank_prod, finrank_self, hEV, hte, hEW])
  obtain ⟨κ, hκ⟩ := HomologicalOrientation.exists_forall_eq_localHomologyPointCross_right
    (finrank_self ℝ) hEV hte hEW (ω.comap hΦ) realHomologicalOrientation v
  refine ⟨κ, fun s h κ' hκ' ↦ ?_⟩
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ hΦ rfl h d
  refine (realLocalOrientation s).property.localHomologyPointCross_right_injective
    (E := ℝ) (F := EV) (finrank_self ℝ) hte ((ConcreteCategory.bijective_of_isIso
      (localHomologyMap (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) Φ h d)).1 ?_)
  rw [← hκ', ← realHomologicalOrientation_apply, ← hκ]
  exact ω.localHomologyMap_comap_apply hΦ (s, v) h

end Line

section Sign

variable {A B V W : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace V]
  [TopologicalSpace W] [T2Space A] [T2Space B] [T2Space V] [T2Space W] {EA EB EV EW : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [ChartedSpace EA A]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [ChartedSpace EB B]
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [ChartedSpace EV V]
  [NormedAddCommGroup EW] [NormedSpace ℝ EW] [FiniteDimensional ℝ EW] [ChartedSpace EW W]
  {p q r m n e e' d : ℕ} {a : A} {b : B} {v : V}

/-- The increasing chart `t ↦ exp t` of the positive half-line. -/
private def expMap : C(ℝ, ℝ) := ⟨Real.exp, Real.continuous_exp⟩

/-- The decreasing chart `t ↦ -exp t` of the negative half-line. -/
private def negExpMap : C(ℝ, ℝ) := ⟨fun t ↦ -Real.exp t, Real.continuous_exp.neg⟩

private lemma strictMono_expMap : StrictMono expMap := Real.exp_strictMono

private lemma strictAnti_negExpMap : StrictAnti negExpMap := fun _ _ h ↦
  neg_lt_neg (Real.exp_strictMono h)

/-- **The sign at a corner**, along a chart `Φ` of a neighbourhood of the corner in which the two
faces are the two half-spaces. -/
private lemma localHomologyPointCross_eq_of_isOpenEmbedding (hEA : finrank ℝ EA = p)
    (hEB : finrank ℝ EB = q) (hEV : finrank ℝ EV = r) (hEW : finrank ℝ EW = d)
    (hm : p + q = m) (hn : q + r = n) (hmr : m + r = e) (hte : 1 + e = d) (htn : 1 + n = e')
    (hd : p + e' = d) (ω : HomologicalOrientation W EW d) {Φ : C(ℝ × ((A × B) × V), W)}
    (hΦ : IsOpenEmbedding Φ)
    (θ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({(a, b)} : Set (A × B)) m)
    (α : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({a} : Set A) p)
    (β : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({b} : Set B) q)
    (γ : LocalOrientation V v r)
    (hp' : Φ.comp (expMap.prodMap (.id _)) ⁻¹' {Φ (expMap 0, ((a, b), v))} ⊆
      {((0 : ℝ), ((a, b), v))})
    (hpos : (ω (Φ (expMap 0, ((a, b), v)))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (Φ.comp (expMap.prodMap (.id _))) hp' d (localHomologyPointCross hte
        (realLocalOrientation 0).val (localHomologyPointCross hmr θ γ.val)))
    (hn' : (Φ.comp (negExpMap.prodMap (.id _))).comp shuffle ⁻¹' {Φ (negExpMap 0, ((a, b), v))} ⊆
      {(a, ((0 : ℝ), (b, v)))})
    (hneg : (ω (Φ (negExpMap 0, ((a, b), v)))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ((Φ.comp (negExpMap.prodMap (.id _))).comp shuffle) hn' d (localHomologyPointCross hd
        α (localHomologyPointCross htn (realLocalOrientation 0).val
          (localHomologyPointCross hn β γ.val)))) :
    localHomologyPointCross hm α β = ((-1 : ℤ) ^ (p + 1)) • θ := by
  let : ChartedSpace (EA × EB) (A × B) := prodChartedSpace EA A EB B
  let : ChartedSpace ((EA × EB) × EV) ((A × B) × V) := prodChartedSpace (EA × EB) (A × B) EV V
  have hAB : finrank ℝ (EA × EB) = m := by rw [finrank_prod, hEA, hEB, hm]
  have hK : finrank ℝ ((EA × EB) × EV) = e := by rw [finrank_prod, hAB, hEV, hmr]
  -- Along `ℝ` the orientation is the product with one class `κ`.
  obtain ⟨κ, hκ⟩ := exists_forall_eq_of_eq_localHomologyMap hK hEW hte ω hΦ ((a, b), v)
  have hinj (s : ℝ) : Φ ⁻¹' {Φ (s, ((a, b), v))} ⊆ {(s, ((a, b), v))} :=
    fun _ hw ↦ hΦ.injective hw
  -- On the positive side, `κ = θ × γ`.
  have hκθ : κ = localHomologyPointCross hmr θ γ.val := by
    have h₁ : expMap ⁻¹' {expMap 0} ⊆ {0} := fun _ hw ↦ strictMono_expMap.injective hw
    have h₂ : expMap.prodMap (.id ((A × B) × V)) ⁻¹' {(expMap 0, ((a, b), v))} ⊆
        {((0 : ℝ), ((a, b), v))} :=
      fun _ hw ↦ (strictMono_expMap.injective.prodMap Function.injective_id) hw
    refine hκ _ (hinj _) _ (hpos.trans ?_)
    rw [← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₂ (hinj _) hp',
      localHomologyMap_prodMap_id_localHomologyPointCross _ h₁,
      localHomologyMap_realLocalOrientation_of_strictMono strictMono_expMap rfl]
  -- On the negative side, `κ = -(-1) ^ p • ((α × β) × γ)`.
  have hκα : κ = ((-1 : ℤ) ^ (p + 1)) •
      localHomologyPointCross hmr (localHomologyPointCross hm α β) γ.val := by
    have h₁ : negExpMap ⁻¹' {negExpMap 0} ⊆ {0} := fun _ hw ↦ strictAnti_negExpMap.injective hw
    have h₂ : negExpMap.prodMap (.id ((A × B) × V)) ⁻¹' {(negExpMap 0, ((a, b), v))} ⊆
        {((0 : ℝ), ((a, b), v))} :=
      fun _ hw ↦ (strictAnti_negExpMap.injective.prodMap Function.injective_id) hw
    have h₃ : Φ.comp (negExpMap.prodMap (.id ((A × B) × V))) ⁻¹'
        {Φ (negExpMap 0, ((a, b), v))} ⊆ {((0 : ℝ), ((a, b), v))} := fun _ hw ↦ h₂ (hinj _ hw)
    have h₄ : shuffle ⁻¹' {((0 : ℝ), ((a, b), v))} ⊆ {(a, ((0 : ℝ), (b, v)))} :=
      fun _ hw ↦ injective_shuffle hw
    refine hκ _ (hinj _) _ (hneg.trans ?_)
    rw [← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₄ h₃ hn',
      localHomologyMap_shuffle hEA (finrank_self ℝ) hm hn hmr hte htn hd, map_zsmul,
      ← localHomologyMap_comp_of_apply_eq_apply _ (fun _ ↦ rfl) h₂ (hinj _) h₃,
      localHomologyMap_prodMap_id_localHomologyPointCross _ h₁,
      localHomologyMap_realLocalOrientation_of_strictAnti strictAnti_negExpMap rfl,
      ← neg_one_zsmul (realLocalOrientation _).val, localHomologyPointCross_zsmul_left,
      localHomologyPointCross_zsmul_right, map_zsmul, map_zsmul, smul_smul, mul_one, pow_succ]
  -- Cancel `γ`.
  refine γ.property.localHomologyPointCross_left_injective (E := EA × EB) hAB hEV hmr ?_
  have key := congrArg (((-1 : ℤ) ^ (p + 1)) • ·) (hκθ.symm.trans hκα)
  simp only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at key
  exact key.symm.trans (localHomologyPointCross_zsmul_left hmr _ θ γ.val).symm

end Sign

/-! ### The chart of a collar in the interior -/

section Interior

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] {ι : M → X}

omit [TopologicalSpace M] in
/-- The complement of the interior is collared, when it is the image of a collared map. -/
private lemma isCollared_subtypeVal_compl_range {N : Type*} [TopologicalSpace N] {f : N → X}
    (hιf : range ι = (range f)ᶜ) (hf : IsCollared f) :
    IsCollared (Subtype.val : ↥((range ι)ᶜ : Set X) → X) := by
  rw [hιf, compl_compl]
  exact hf.subtypeVal_range

/-- The part of positive depth of a collar, as an open embedding into the interior. -/
private lemma exists_isOpenEmbedding_interior (hι : IsOpenEmbedding ι)
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c) :
    ∃ l : C(ℝ × ↥((range ι)ᶜ : Set X), M), IsOpenEmbedding l ∧
      ∀ t z, ι (l (t, z)) = c (z, IsCollar.sigmoidDepth t) := by
  have hmem (w : ℝ × ↥((range ι)ᶜ : Set X)) : c (w.2, IsCollar.sigmoidDepth w.1) ∈ range ι := by
    by_contra h
    have h₀ := hc.isOpenEmbedding.injective (hc.apply_zero ⟨_, h⟩)
    have h₁ := congrArg (fun q ↦ (q.2 : ℝ)) h₀
    simp only [IsCollar.coe_sigmoidDepth] at h₁
    exact (Real.sigmoid_pos w.1).ne h₁
  choose l hl using hmem
  have hlo : IsOpenEmbedding l := (IsOpenEmbedding.of_comp_iff l hι).1 <|
    (funext hl : ι ∘ l = c ∘ Prod.map id IsCollar.sigmoidDepth ∘ Homeomorph.prodComm ℝ _) ▸
      hc.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap
        IsCollar.isOpenEmbedding_sigmoidDepth).comp (Homeomorph.prodComm ℝ _).isOpenEmbedding)
  exact ⟨⟨l, hlo.continuous⟩, hlo, fun t z ↦ hl (t, z)⟩

variable [T2Space X] [CompactSpace X] [T2Space M] {N : Type*} [TopologicalSpace N] {f : N → X}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F ↥((range ι)ᶜ : Set X)] {m n : ℕ}

/-- In the chart of a collar in the interior, an orientation is the product of the positive
orientation of the depth with the boundary orientation. -/
private lemma coe_apply_eq_localHomologyMap_boundary (o : HomologicalOrientation M E n)
    (hn : finrank ℝ E = n) (hι : IsOpenEmbedding ι) (hιf : range ι = (range f)ᶜ)
    (hf : IsCollared f) (hnm : m + 1 = n) (hmn : 1 + m = n)
    {c : ↥((range ι)ᶜ : Set X) × Ico (0 : ℝ) 1 → X}
    (hc : IsCollar (Subtype.val : ↥((range ι)ᶜ : Set X) → X) c)
    {l : C(ℝ × ↥((range ι)ᶜ : Set X), M)}
    (hl : ∀ t z, ι (l (t, z)) = c (z, IsCollar.sigmoidDepth t)) (z : ↥((range ι)ᶜ : Set X))
    (h : l ⁻¹' {l (0, z)} ⊆ {((0 : ℝ), z)}) :
    (o (l (0, z))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) l h n
      (localHomologyPointCross hmn (realLocalOrientation 0).val
        (o.boundary (F := F) hn hι hιf hf hnm z).val) := by
  subst hnm
  have hx : ι (l (0, z)) = c (z, CollarModel.half) := by rw [hl, IsCollar.sigmoidDepth_zero]
  have hi : (⟨ι, hι.continuous⟩ : C(M, X)) ⁻¹' {c (z, CollarModel.half)} ⊆ {l (0, z)} :=
    fun _ hy ↦ hι.injective (hy.trans hx.symm)
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ hι hx hi (m + 1)
  refine (ConcreteCategory.bijective_of_isIso (localHomologyMap (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨ι, hι.continuous⟩ hi (m + 1))).1 ?_
  rw [localHomologyMap_comp_of_apply_eq_apply _ (fun w ↦ (hl w.1 w.2).trans
    (congrArg c (CollarModel.cylinderChart_apply w).symm)) h hi
    (hc.preimage_comp_cylinderChart_apply_half z).subset, localHomologyPointCross_eq_eqToHom]
  exact o.localHomologyMap_coe_apply_eq_crossLeft_boundary (F := F) hn hι hιf hf hc z hx

end Interior

/-! ### The chart of a corner -/

section Chart

/-- The depth `|s| / (1 + |s|)` in the two collars at the normal coordinate `s` of a corner. -/
private def cornerDepth : C(ℝ, Ico (0 : ℝ) 1) where
  toFun s := ⟨|s| / (1 + |s|), by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop)
    fun s ↦ by positivity) _

private lemma cornerDepth_zero : cornerDepth 0 = ⟨0, by norm_num⟩ :=
  Subtype.ext (by simp [cornerDepth])

private lemma cornerDepth_exp (t : ℝ) : cornerDepth (Real.exp t) = IsCollar.sigmoidDepth t := by
  refine Subtype.ext ?_
  have := Real.exp_pos t
  simp only [cornerDepth, ContinuousMap.coe_mk, IsCollar.coe_sigmoidDepth, Real.sigmoid_def,
    abs_of_pos this, Real.exp_neg]
  field_simp
  ring

private lemma cornerDepth_neg (s : ℝ) : cornerDepth (-s) = cornerDepth s :=
  Subtype.ext (by simp [cornerDepth])

variable {A B V W P Q NP NQ : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace NP] [TopologicalSpace NQ] {ιP : NP → P} {ιQ : NQ → Q}
  {gP : C(P × V, W)} {gQ : C(A × Q, W)} {cP : C(A × B, ↥((range ιP)ᶜ : Set P))}
  {cQ : C(B × V, ↥((range ιQ)ᶜ : Set Q))}

/-- **The chart of a corner.** Two families of collar rays starting at a corner, in the two faces
which meet there, glue to a map on `ℝ × ((A × B) × V)`. -/
private lemma exists_corner_chart
    (hg : ∀ a b v, gP ((cP (a, b) : P), v) = gQ (a, (cQ (b, v) : Q)))
    {κP : ↥((range ιP)ᶜ : Set P) × Ico (0 : ℝ) 1 → P} (hκP : IsCollar Subtype.val κP)
    {κQ : ↥((range ιQ)ᶜ : Set Q) × Ico (0 : ℝ) 1 → Q} (hκQ : IsCollar Subtype.val κQ)
    {lP : C(ℝ × ↥((range ιP)ᶜ : Set P), NP)}
    (hlP : ∀ t z, ιP (lP (t, z)) = κP (z, IsCollar.sigmoidDepth t))
    {lQ : C(ℝ × ↥((range ιQ)ᶜ : Set Q), NQ)}
    (hlQ : ∀ t z, ιQ (lQ (t, z)) = κQ (z, IsCollar.sigmoidDepth t)) :
    ∃ Φ : C(ℝ × ((A × B) × V), W),
      (∀ a b v, Φ (0, ((a, b), v)) = gP ((cP (a, b) : P), v)) ∧
      (∀ t a b v, Φ (expMap t, ((a, b), v)) = gP (ιP (lP (t, cP (a, b))), v)) ∧
      ∀ t a b v, Φ (negExpMap t, ((a, b), v)) = gQ (a, ιQ (lQ (t, cQ (b, v)))) := by
  have := hκP.isOpenEmbedding.continuous
  have := hκQ.isOpenEmbedding.continuous
  refine ⟨⟨fun w ↦ if 0 ≤ w.1 then gP (κP (cP w.2.1, cornerDepth w.1), w.2.2) else
    gQ (w.2.1.1, κQ (cQ (w.2.1.2, w.2.2), cornerDepth w.1)), ?_⟩, fun a b v ↦ ?_,
    fun t a b v ↦ ?_, fun t a b v ↦ ?_⟩
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_fst ?_
    rintro ⟨_, k⟩ rfl
    simp only [cornerDepth_zero, hκP.apply_zero, hκQ.apply_zero]
    exact hg _ _ _
  · simp only [ContinuousMap.coe_mk, le_refl, ite_true, cornerDepth_zero, hκP.apply_zero]
  · simp only [expMap, ContinuousMap.coe_mk, (Real.exp_pos t).le, ite_true, cornerDepth_exp, hlP]
  · simp only [negExpMap, ContinuousMap.coe_mk, not_le.2 (neg_lt_zero.2 (Real.exp_pos t)),
      ite_false, cornerDepth_neg, cornerDepth_exp, hlQ]

/-- The chart of a corner is injective when the two faces are embedded with disjoint interiors. -/
private lemma injective_corner_chart
    (hg : ∀ a b v, gP ((cP (a, b) : P), v) = gQ (a, (cQ (b, v) : Q)))
    (hgP : Function.Injective gP) (hgQ : Function.Injective gQ)
    (hdisj : ∀ x v a y, gP (ιP x, v) ≠ gQ (a, ιQ y))
    (hιP : Function.Injective ιP) (hιQ : Function.Injective ιQ)
    (hcP : Function.Injective cP) (hcQ : Function.Injective cQ)
    {lP : C(ℝ × ↥((range ιP)ᶜ : Set P), NP)} (hlP : Function.Injective lP)
    {lQ : C(ℝ × ↥((range ιQ)ᶜ : Set Q), NQ)} (hlQ : Function.Injective lQ)
    {Φ : C(ℝ × ((A × B) × V), W)}
    (h₀ : ∀ a b v, Φ (0, ((a, b), v)) = gP ((cP (a, b) : P), v))
    (h₁ : ∀ t a b v, Φ (expMap t, ((a, b), v)) = gP (ιP (lP (t, cP (a, b))), v))
    (h₂ : ∀ t a b v, Φ (negExpMap t, ((a, b), v)) = gQ (a, ιQ (lQ (t, cQ (b, v))))) :
    Function.Injective Φ := by
  have hsign (s : ℝ) : s = 0 ∨ (∃ t, s = expMap t) ∨ ∃ t, s = negExpMap t := by
    rcases lt_trichotomy s 0 with hs | hs | hs
    · exact .inr (.inr ⟨Real.log (-s), by simp [negExpMap, Real.exp_log_of_neg hs]⟩)
    · exact .inl hs
    · exact .inr (.inl ⟨Real.log s, by simp [expMap, Real.exp_log hs]⟩)
  have h₀' (a b v) : Φ (0, ((a, b), v)) = gQ (a, (cQ (b, v) : Q)) := (h₀ a b v).trans (hg a b v)
  have hP (z : ↥((range ιP)ᶜ : Set P)) (x) (v v' : V) : gP ((z : P), v) ≠ gP (ιP x, v') :=
    fun h ↦ z.property ⟨x, (Prod.ext_iff.1 (hgP h)).1.symm⟩
  have hQ (z : ↥((range ιQ)ᶜ : Set Q)) (y) (a a' : A) : gQ (a, (z : Q)) ≠ gQ (a', ιQ y) :=
    fun h ↦ z.property ⟨y, (Prod.ext_iff.1 (hgQ h)).2.symm⟩
  rintro ⟨s, ⟨a, b⟩, v⟩ ⟨s', ⟨a', b'⟩, v'⟩ h
  rcases hsign s with rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
    rcases hsign s' with rfl | ⟨t', rfl⟩ | ⟨t', rfl⟩
  · rw [h₀, h₀] at h
    obtain ⟨hz, rfl⟩ := Prod.mk.inj (hgP h)
    rw [hcP (Subtype.ext hz)]
  · rw [h₀, h₁] at h
    exact (hP _ _ _ _ h).elim
  · rw [h₀', h₂] at h
    exact (hQ _ _ _ _ h).elim
  · rw [h₀, h₁] at h
    exact (hP _ _ _ _ h.symm).elim
  · rw [h₁, h₁] at h
    obtain ⟨hz, rfl⟩ := Prod.mk.inj (hgP h)
    obtain ⟨rfl, hz'⟩ := Prod.mk.inj (hlP (hιP hz))
    rw [hcP hz']
  · rw [h₁, h₂] at h
    exact (hdisj _ _ _ _ h).elim
  · rw [h₀', h₂] at h
    exact (hQ _ _ _ _ h.symm).elim
  · rw [h₁, h₂] at h
    exact (hdisj _ _ _ _ h.symm).elim
  · rw [h₂, h₂] at h
    obtain ⟨rfl, hz⟩ := Prod.mk.inj (hgQ h)
    obtain ⟨rfl, hz'⟩ := Prod.mk.inj (hlQ (hιQ hz))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hcQ hz')
    rfl

end Chart

/-! ### The corner theorem -/

namespace HomologicalOrientation

variable {A B V W P Q NP NQ : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace NP]
  [TopologicalSpace NQ] [T2Space A] [T2Space B] [T2Space V] [T2Space W] [T2Space P] [T2Space Q]
  [T2Space NP] [T2Space NQ] [CompactSpace P] [CompactSpace Q]
  {EA EB EV EW EP EQ FP FQ : Type}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA] [ChartedSpace EA A]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB] [ChartedSpace EB B]
  [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV] [ChartedSpace EV V]
  [NormedAddCommGroup EW] [NormedSpace ℝ EW] [FiniteDimensional ℝ EW] [ChartedSpace EW W]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP] [ChartedSpace EP NP]
  [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ] [ChartedSpace EQ NQ]
  [NormedAddCommGroup FP] [NormedSpace ℝ FP] [FiniteDimensional ℝ FP]
  [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [FiniteDimensional ℝ FQ]
  {ιP : NP → P} {ιQ : NQ → Q} [ChartedSpace FP ↥((range ιP)ᶜ : Set P)]
  [ChartedSpace FQ ↥((range ιQ)ᶜ : Set Q)] {DP DQ : Type*} [TopologicalSpace DP]
  [TopologicalSpace DQ] {fP : DP → P} {fQ : DQ → Q} {p q r m n k l d : ℕ}

/-- The local orientation at a point, read at an equal point. -/
private lemma coe_apply_eq_localHomologyMap_of_eq (ω : HomologicalOrientation W EW d) {w w' : W}
    (hw : w = w') {S : Type} [TopologicalSpace S] {s : S} {u : C(S, W)}
    (h : u ⁻¹' {w} ⊆ {s}) (c : localHomology (A := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ({s} : Set S) d)
    (hω : ∀ h' : u ⁻¹' {w'} ⊆ {s},
      (ω w').val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) u h' d c) :
    (ω w).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) u h d c := by
  subst hw
  exact hω h

/-- **The sign at a corner.** Let `P` and `Q` be compact Hausdorff spaces with collared boundaries
`∂P` and `∂Q` and with interiors `NP` and `NQ`, oriented by `oP` and `oQ`. Let `A`, `B`, `V` and `W`
be manifolds oriented by `oA`, `oB`, `oV` and `ω`, with `A` of dimension `p` and `V` nonempty. Let
`gP : P × V → W` and `gQ : A × Q → W` be continuous injective maps with disjoint images of the
interiors `NP × V` and `A × NQ`, and let `cP : A × B → ∂P` and `cQ : B × V → ∂Q` be open
embeddings with `gP (cP (a, b), v) = gQ (a, cQ (b, v))`: the two faces `P × V` and `A × Q` of `W`
meet along the corner `A × B × V`. Suppose that

* on `NP × V` and on `A × NQ` the orientation `ω` is the product orientation;
* on `B × V` the boundary orientation of `oQ` is the product orientation.

Then on `A × B` the product orientation is `(-1) ^ (p + 1)` times the boundary orientation of
`oP`. -/
theorem localHomologyMap_localHomologyPointCross_eq_neg_one_pow_smul_boundary
    (oA : HomologicalOrientation A EA p) (oB : HomologicalOrientation B EB q)
    (oV : HomologicalOrientation V EV r) (oP : HomologicalOrientation NP EP k)
    (oQ : HomologicalOrientation NQ EQ l) (ω : HomologicalOrientation W EW d)
    (hEA : finrank ℝ EA = p) (hEB : finrank ℝ EB = q) (hEV : finrank ℝ EV = r)
    (hEW : finrank ℝ EW = d) (hEP : finrank ℝ EP = k) (hEQ : finrank ℝ EQ = l)
    (hιP : IsOpenEmbedding ιP) (hιfP : range ιP = (range fP)ᶜ) (hfP : IsCollared fP)
    (hιQ : IsOpenEmbedding ιQ) (hιfQ : range ιQ = (range fQ)ᶜ) (hfQ : IsCollared fQ)
    (hm : p + q = m) (hn : q + r = n) (hmk : m + 1 = k) (hnl : n + 1 = l) (hkd : k + r = d)
    (hld : p + l = d) {gP : C(P × V, W)} {gQ : C(A × Q, W)} (hgP : Function.Injective gP)
    (hgQ : Function.Injective gQ) (hdisj : ∀ x v a y, gP (ιP x, v) ≠ gQ (a, ιQ y))
    {cP : C(A × B, ↥((range ιP)ᶜ : Set P))} (hcP : IsOpenEmbedding cP)
    {cQ : C(B × V, ↥((range ιQ)ᶜ : Set Q))} (hcQ : IsOpenEmbedding cQ)
    (hg : ∀ a b v, gP ((cP (a, b) : P), v) = gQ (a, (cQ (b, v) : Q)))
    (hωP : ∀ x v (h : (⟨fun w ↦ gP (ιP w.1, w.2), gP.continuous.comp
        (hιP.continuous.prodMap continuous_id)⟩ : C(NP × V, W)) ⁻¹'
        {gP (ιP x, v)} ⊆ {(x, v)}),
      (ω (gP (ιP x, v))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) _ h d
        (localHomologyPointCross hkd (oP x).val (oV v).val))
    (hωQ : ∀ a y (h : (⟨fun w ↦ gQ (w.1, ιQ w.2), gQ.continuous.comp
        (continuous_id.prodMap hιQ.continuous)⟩ : C(A × NQ, W)) ⁻¹'
        {gQ (a, ιQ y)} ⊆ {(a, y)}),
      (ω (gQ (a, ιQ y))).val = localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) _ h d
        (localHomologyPointCross hld (oA a).val (oQ y).val))
    (hQ : ∀ b v (h : cQ ⁻¹' {cQ (b, v)} ⊆ {(b, v)}),
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) cQ h n
        (localHomologyPointCross hn (oB b).val (oV v).val) =
      (oQ.boundary (F := FQ) hEQ hιQ hιfQ hfQ hnl (cQ (b, v))).val)
    [Nonempty V] (a : A) (b : B) (h : cP ⁻¹' {cP (a, b)} ⊆ {(a, b)}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) cP h m
        (localHomologyPointCross hm (oA a).val (oB b).val) =
      ((-1 : ℤ) ^ (p + 1)) •
        (oP.boundary (F := FP) hEP hιP hιfP hfP hmk (cP (a, b))).val := by
  obtain ⟨v⟩ := ‹Nonempty V›
  -- Collars of the two boundaries, and the chart of the corner that they define.
  obtain ⟨κP, hκP⟩ := isCollared_iff.1 (isCollared_subtypeVal_compl_range hιfP hfP)
  obtain ⟨κQ, hκQ⟩ := isCollared_iff.1 (isCollared_subtypeVal_compl_range hιfQ hfQ)
  obtain ⟨lP, hlPo, hlP⟩ := exists_isOpenEmbedding_interior hιP hκP
  obtain ⟨lQ, hlQo, hlQ⟩ := exists_isOpenEmbedding_interior hιQ hκQ
  obtain ⟨Φ, h₀, h₁, h₂⟩ := exists_corner_chart hg hκP hκQ hlP hlQ
  have hΦ : IsOpenEmbedding Φ := by
    let : ChartedSpace (EA × EB) (A × B) := prodChartedSpace EA A EB B
    let : ChartedSpace ((EA × EB) × EV) ((A × B) × V) := prodChartedSpace (EA × EB) (A × B) EV V
    let : ChartedSpace (ℝ × ((EA × EB) × EV)) (ℝ × ((A × B) × V)) :=
      prodChartedSpace ℝ ℝ ((EA × EB) × EV) ((A × B) × V)
    refine Φ.continuous.isOpenEmbedding_of_injective (E := ℝ × ((EA × EB) × EV)) (F := EW)
      (injective_corner_chart hg hgP hgQ hdisj hιP.injective hιQ.injective hcP.injective
        hcQ.injective hlPo.injective hlQo.injective h₀ h₁ h₂) ?_
    simp only [finrank_prod, finrank_self]
    omega
  -- The boundary orientation of `P` at the corner, read on `A × B`.
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) cP hcP rfl h m
  obtain ⟨θ, hθ⟩ := (ConcreteCategory.bijective_of_isIso (localHomologyMap (A := ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) cP h m)).2
      (oP.boundary (F := FP) hEP hιP hιfP hfP hmk (cP (a, b))).val
  rw [← hθ, ← map_zsmul]
  congr 1
  have h1m : 1 + m = k := by omega
  have h1n : 1 + n = l := by omega
  have hte : 1 + (m + r) = d := by omega
  have hinjP : Function.Injective fun w : NP × V ↦ gP (ιP w.1, w.2) :=
    hgP.comp (hιP.injective.prodMap Function.injective_id)
  have hinjQ : Function.Injective fun w : A × NQ ↦ gQ (w.1, ιQ w.2) :=
    hgQ.comp (Function.injective_id.prodMap hιQ.injective)
  refine localHomologyPointCross_eq_of_isOpenEmbedding (EA := EA) (EB := EB) (EV := EV) (EW := EW)
    hEA hEB hEV hEW hm hn rfl hte h1n hld ω hΦ θ _ _ (oV v)
    (fun _ hw ↦ (hΦ.injective.comp (strictMono_expMap.injective.prodMap
      Function.injective_id)) hw) ?_
    (fun _ hw ↦ (hΦ.injective.comp (strictAnti_negExpMap.injective.prodMap
      Function.injective_id)).comp injective_shuffle hw) ?_
  · refine coe_apply_eq_localHomologyMap_of_eq ω (h₁ 0 a b v) _ _ fun h' ↦ ?_
    rw [hωP _ v fun _ hw ↦ hinjP hw, coe_apply_eq_localHomologyMap_boundary (F := FP) oP hEP hιP
      hιfP hfP hmk h1m hκP hlP (cP (a, b)) fun _ hw ↦ hlPo.injective hw, ← hθ]
    exact localHomologyMap_iterate_left hlPo.injective hcP.injective h1m hkd rfl hte _ θ _ _ _ _
      (fun t k v ↦ h₁ t k.1 k.2 v) h'
  · refine coe_apply_eq_localHomologyMap_of_eq ω (h₂ 0 a b v) _ _ fun h' ↦ ?_
    rw [hωQ a _ fun _ hw ↦ hinjQ hw, coe_apply_eq_localHomologyMap_boundary (F := FQ) oQ hEQ hιQ
      hιfQ hfQ hnl h1n hκQ hlQ (cQ (b, v)) fun _ hw ↦ hlQo.injective hw,
      ← hQ b v fun _ hw ↦ hcQ.injective hw]
    exact localHomologyMap_iterate_right hlQo.injective hcQ.injective h1n hld _ _ _ _ _ _
      (fun a t k ↦ h₂ t a k.1 k.2) h'

end HomologicalOrientation

end TauCeti
