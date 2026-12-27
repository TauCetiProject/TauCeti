/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import Mathlib.Topology.Homotopy.Path
import TauCeti.Topology.Algebra.Group.LocalHom.Lift

/-!
# Continuous homotopies between the paths of diffeotopies

Let `G` be a topological group of diffeomorphisms of a manifold `M`, given by a homomorphism
`ι : G → Diff(M)`, for instance the symplectomorphisms supported in a compact set. A diffeotopy `Φ`
with time slices in `G` traces a path `p` in `G`, with `ι (p t) = φ_t`. This file compares two
notions of homotopy, with fixed ends, between two such diffeotopies: smooth homotopy through a
subgroup `S` (`TauCeti.Diffeotopy.HomotopicWith S`), and continuous homotopy of the paths in `G`
(`Path.Homotopic`).

* If the topology of `G` is the weak Whitney topology, a smooth homotopy is a continuous one
  (`TauCeti.Diffeotopy.HomotopicWith.path_homotopic`).
* Conversely, suppose that this is true locally: near the identity, every element of `G` is reached
  by a diffeotopy which stays near the identity, and two diffeotopies which stay near the identity
  and have the same end are homotopic through `S`. Then diffeotopies whose paths are homotopic in
  `G` are homotopic through `S`
  (`TauCeti.Diffeotopy.homotopicWith_of_path_homotopic`).

For the second statement, the path class `f g` of a short diffeotopy ending at `g` is a local
homomorphism `f` from `G` to the group `TauCeti.Diffeotopy.PathClass S`. Along a path `p` traced by
`Φ`, the class of the initial part of `Φ` up to the time `t` is a lift of `p` along `f`, since the
initial parts up to two nearby times differ by a short diffeotopy. So the class of `Φ` only depends
on the homotopy class of `p`, by the principle of monodromy
(`TauCeti.eq_of_homotopic_of_eventually_eq_map_mul_inv_mul`).

## References

* C. Chevalley, *Theory of Lie groups I*, Princeton University Press (1946), Chapter II, § VII
  (the principle of monodromy).
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford, 2017,
  Section 10.2 (the universal cover of the identity component of the symplectomorphism group).
-/

public section

open Filter Topology unitInterval
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.Diffeotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {S : Subgroup (M ≃ₘ^n⟮J, J⟯ M)} {Φ Ψ : Diffeotopy J n M}
  {G : Type*} [Group G] [TopologicalSpace G] (ι : G →* M ≃ₘ^n⟮J, J⟯ M)

/-- **Smooth homotopies of diffeotopies are continuous homotopies of paths.** Let `G` be a group of
diffeomorphisms containing `S`, with the weak Whitney topology, and let `Φ` and `Ψ` trace the paths
`p` and `q` in `G`. If `Φ` and `Ψ` are homotopic through `S`, then `p` and `q` are homotopic in `G`
with fixed ends. -/
theorem HomotopicWith.path_homotopic [IsManifold J n M]
    (hι : IsEmbedding fun g ↦ (ι g).toContMDiffMap) (hS : S ≤ ι.range)
    (h : HomotopicWith S Φ Ψ) {g : G} {p q : Path 1 g} (hp : ∀ t, ι (p t) = Φ.timeSlice t)
    (hq : ∀ t, ι (q t) = Ψ.timeSlice t) : p.Homotopic q := by
  obtain ⟨K, K', hK, hKS⟩ := homotopicWith_iff.1 h
  obtain ⟨hKc, hK₀, hK₁, hK0, hK1, -⟩ := isHomotopy_iff.1 hK
  have hex (x : I × I) : ∃ k : G, ⇑(ι k) = fun y ↦ K ((y, x.2), x.1) := by
    obtain ⟨f, hf, hfK⟩ := hKS x.2 x.1
    obtain ⟨k, rfl⟩ := hS hf
    exact ⟨k, hfK⟩
  choose k hk using hex
  have hinj {a b : G} (hab : ⇑(ι a) = ι b) : a = b := hι.injective (ContMDiffMap.ext fun x ↦ by
    simpa using congrFun hab x)
  have hkc : Continuous k := by
    refine hι.isInducing.continuous_iff.2
      (ContMDiff.continuous_manifoldWeakWhitney (I' := (𝓡∂ 1).prod (𝓡∂ 1)) ?_)
    refine (hKc.comp ((contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
      (contMDiff_fst.comp contMDiff_fst))).congr fun x ↦ ?_
    simp [hk]
  refine ⟨{ toFun := k, continuous_toFun := hkc, map_zero_left := fun t ↦ hinj ?_
            map_one_left := fun t ↦ hinj ?_, prop' := fun s t ht ↦ hinj ?_ }⟩
  · ext y
    simp [hk, hK₀, hp]
  · ext y
    simp [hk, hK₁, hq]
  · ext y
    rcases ht with rfl | rfl
    · simp [hk, hK0]
    · simpa [hk, hK1, final_apply] using congr($(hp 1) y).symm

/-- The initial part of a diffeotopy tracing the path `p`, up to the time `t`, traces the initial
part of `p`. -/
private theorem map_mul_eq_timeSlice_initialPart {g : G} {p : Path 1 g}
    (hp : ∀ t, ι (p t) = Φ.timeSlice t) (t r : I) :
    ι (p (t * r)) = (Φ.initialPart t).timeSlice r := by
  rw [hp, timeSlice_initialPart]

/-- A diffeotopy tracing a path whose points are sent by `ι` into `S` is a diffeotopy through
`S`. -/
private theorem mem_sliceSubgroup_of_trace {g : G} {p : Path 1 g} (hS : ∀ t, ι (p t) ∈ S)
    (hp : ∀ t, ι (p t) = Φ.timeSlice t) : Φ ∈ sliceSubgroup S :=
  mem_sliceSubgroup.2 fun t ↦ hp t ▸ hS t

/-- The class of the initial part of a diffeotopy through `S` up to the time `t`. -/
private noncomputable def initialClass (hn : n ≤ ∞) (hΦ : Φ ∈ sliceSubgroup S) (t : I) :
    PathClass S hn :=
  PathClass.mk S hn ⟨Φ.initialPart t, initialPart_mem_sliceSubgroup hΦ t⟩

private theorem initialClass_zero (hn : n ≤ ∞) (hΦ : Φ ∈ sliceSubgroup S) :
    initialClass hn hΦ 0 = 1 := by
  rw [initialClass, ← map_one (PathClass.mk S hn)]
  congr 2
  rw [initialPart_zero, one_def]

private theorem initialClass_one (hn : n ≤ ∞) (hΦ : Φ ∈ sliceSubgroup S) :
    initialClass hn hΦ 1 = PathClass.mk S hn ⟨Φ, hΦ⟩ := by
  simp only [initialClass, initialPart_one]

variable [IsTopologicalGroup G]

/-- If the class of a diffeotopy tracing a path in the neighbourhood `V` of `1` is `f` of its end,
then the class of the initial part of `Φ` is a lift along `f` of the path traced by `Φ`. -/
private theorem eventually_initialClass_eq (hn : n ≤ ∞)
    (hS : ∀ {g : G} (p : Path 1 g) (t : I), ι (p t) ∈ S) {V : Set G}
    (hV : V ∈ 𝓝 1) {f : G → PathClass S hn}
    (hf : ∀ {g : G} (p : Path 1 g) (Φ : Diffeotopy J n M) (hΦ : Φ ∈ sliceSubgroup S),
      (∀ t, ι (p t) = Φ.timeSlice t) → (∀ t, p t ∈ V) → PathClass.mk S hn ⟨Φ, hΦ⟩ = f g)
    {g : G} {p : Path 1 g} (hp : ∀ t, ι (p t) = Φ.timeSlice t) (hΦ : Φ ∈ sliceSubgroup S) (t : I) :
    ∀ᶠ x : I × I in 𝓝 (t, t),
      initialClass hn hΦ x.2 = f (p x.2 * (p x.1)⁻¹) * initialClass hn hΦ x.1 := by
  -- For `x` and `y` near `t`, the path `r ↦ p (y r) * (p (x r))⁻¹` stays in `V`.
  have hc : Continuous fun x : (I × I) × I ↦ p (x.1.2 * x.2) * (p (x.1.1 * x.2))⁻¹ := by fun_prop
  have hev : ∀ᶠ x : I × I in 𝓝 (t, t), ∀ r ∈ (Set.univ : Set I),
      p (x.2 * r) * (p (x.1 * r))⁻¹ ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun r _ ↦
      hc.continuousAt.preimage_mem_nhds (by simpa using hV)
  filter_upwards [hev] with x hx
  let P : Path 1 (p x.2 * (p x.1)⁻¹) :=
    { toFun := fun r ↦ p (x.2 * r) * (p (x.1 * r))⁻¹
      continuous_toFun := hc.comp (by fun_prop : Continuous fun r : I ↦ (x, r))
      source' := by simp
      target' := by simp }
  have hP (r : I) : ι (P r) = (Φ.initialPart x.2 * (Φ.initialPart x.1)⁻¹).timeSlice r := by
    have hPr : P r = p (x.2 * r) * (p (x.1 * r))⁻¹ := rfl
    rw [hPr, map_mul, map_inv, map_mul_eq_timeSlice_initialPart ι hp,
      map_mul_eq_timeSlice_initialPart ι hp]
    simp [mul_def, inv_def, Diffeomorph.mul_def, Diffeomorph.inv_def]
  rw [← hf P _ (mem_sliceSubgroup_of_trace ι (hS P) hP) hP fun r ↦ hx r trivial, initialClass,
    initialClass, ← map_mul]
  congr 1
  ext1
  simp

/-- **Diffeotopies tracing homotopic paths are homotopic, if this holds near the identity.** Let `G`
be a topological group with a homomorphism `ι` to the diffeomorphisms of `M`. Suppose that there
is a neighbourhood `W` of `1` in `G` such that any two diffeotopies tracing paths in `W` from `1` to
the same element are homotopic through `S`, and that for every neighbourhood `V` of `1`, every
element of `G` close enough to `1` is the end of a path in `V` traced by a diffeotopy. Then two
diffeotopies `Φ` and `Ψ` tracing paths `p` and `q` in `G` which are homotopic with fixed ends are
homotopic through `S`. -/
theorem homotopicWith_of_path_homotopic (hn : n ≤ ∞) {W : Set G} (hW : W ∈ 𝓝 1)
    (hWS : ∀ {g : G} (p q : Path 1 g) (Φ Ψ : Diffeotopy J n M), (∀ t, ι (p t) = Φ.timeSlice t) →
      (∀ t, ι (q t) = Ψ.timeSlice t) → (∀ t, p t ∈ W) → (∀ t, q t ∈ W) → HomotopicWith S Φ Ψ)
    (hex : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ g in 𝓝 (1 : G), ∃ (Φ : Diffeotopy J n M) (p : Path 1 g),
      (∀ t, ι (p t) = Φ.timeSlice t) ∧ ∀ t, p t ∈ V)
    {g : G} {p q : Path 1 g} (hp : ∀ t, ι (p t) = Φ.timeSlice t)
    (hq : ∀ t, ι (q t) = Ψ.timeSlice t) (hpq : p.Homotopic q) : HomotopicWith S Φ Ψ := by
  -- `ι` sends the short traced paths into `S`, so the subgroup `ι⁻¹ S` is open, hence closed, and
  -- contains every path from `1`.
  have hS {g' : G} (p' : Path 1 g') (t : I) : ι (p' t) ∈ S := by
    have hO := (S.comap ι).isOpen_of_mem_nhds (g := 1) <| by
      filter_upwards [hex W hW] with k ⟨Φk, pk, hpk, hpkW⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ← pk.target, hpk]
      exact mem_sliceSubgroup.1 (hWS pk pk Φk Φk hpk hpk hpkW hpkW).mem_sliceSubgroup_left 1
    have hp' := (IsClopen.preimage ⟨(S.comap ι).isClosed_of_isOpen hO, hO⟩ p'.continuous).eq_univ
      ⟨0, by simp⟩
    exact (Set.ext_iff.1 hp' t).2 trivial
  obtain ⟨V, hV, hVW⟩ := exists_nhds_one_split hW
  have h1V : (1 : G) ∈ V := mem_of_mem_nhds hV
  have hVW' {v : G} (hv : v ∈ V) : v ∈ W := by simpa using hVW v hv 1 h1V
  -- `f g` is the class of any diffeotopy tracing a path in `V` from `1` to `g`.
  have hf (g : G) : ∃ c : PathClass S hn, ∀ (p : Path 1 g) (Φ : Diffeotopy J n M)
      (hΦ : Φ ∈ sliceSubgroup S), (∀ t, ι (p t) = Φ.timeSlice t) → (∀ t, p t ∈ V) →
        PathClass.mk S hn ⟨Φ, hΦ⟩ = c := by
    by_cases h : ∃ (Φ : Diffeotopy J n M) (p : Path 1 g),
      (∀ t, ι (p t) = Φ.timeSlice t) ∧ ∀ t, p t ∈ V
    · obtain ⟨Φ₀, p₀, hp₀, hp₀V⟩ := h
      exact ⟨PathClass.mk S hn ⟨Φ₀, mem_sliceSubgroup_of_trace ι (hS p₀) hp₀⟩, fun p Φ hΦ hp hpV ↦
        PathClass.mk_eq_mk_iff.2
          (hWS p p₀ Φ Φ₀ hp hp₀ (fun t ↦ hVW' (hpV t)) fun t ↦ hVW' (hp₀V t))⟩
    · exact ⟨1, fun p Φ _ hp hpV ↦ (h ⟨Φ, p, hp, hpV⟩).elim⟩
  choose f hf using hf
  have hΦ := mem_sliceSubgroup_of_trace ι (hS p) hp
  have hΨ := mem_sliceSubgroup_of_trace ι (hS q) hq
  have key := eq_of_homotopic_of_eventually_eq_map_mul_inv_mul (hex V hV) (f := f) ?_ hpq
    (initialClass_zero hn hΦ) (initialClass_zero hn hΨ)
    (eventually_initialClass_eq ι hn @hS hV (hf _) hp hΦ)
    (eventually_initialClass_eq ι hn @hS hV (hf _) hq hΨ)
  · rwa [initialClass_one, initialClass_one, PathClass.mk_eq_mk_iff] at key
  -- The product of two short diffeotopies traces the product of their paths, which stays in `W`.
  rintro a ⟨Φa, pa, hpa, hpaV⟩ b ⟨Φb, pb, hpb, hpbV⟩ ⟨Φc, pc, hpc, hpcV⟩
  have hΦa := mem_sliceSubgroup_of_trace ι (hS pa) hpa
  have hΦb := mem_sliceSubgroup_of_trace ι (hS pb) hpb
  rw [← hf _ pa Φa hΦa hpa hpaV, ← hf _ pb Φb hΦb hpb hpbV,
    ← hf _ pc Φc (mem_sliceSubgroup_of_trace ι (hS pc) hpc) hpc hpcV, ← map_mul,
    PathClass.mk_eq_mk_iff]
  refine hWS pc ((pa.mul pb).cast (one_mul 1).symm rfl) _ _ hpc (fun t ↦ ?_)
    (fun t ↦ hVW' (hpcV t)) fun t ↦ hVW _ (hpaV t) _ (hpbV t)
  rw [Path.cast_coe, Path.mul_apply, map_mul, hpa, hpb]
  simp [mul_def, Diffeomorph.mul_def]

end TauCeti.Diffeotopy
