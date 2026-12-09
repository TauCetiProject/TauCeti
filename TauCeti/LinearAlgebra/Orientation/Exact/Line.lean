/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Orientation.FiberProduct.Line

/-!
# Coefficient transports of orientation lines along short exact sequences

Let `0 → U → V → W → 0` be a short exact sequence of finite-dimensional vector spaces over a
linearly ordered field, with maps `f : U → V` and `g : V → W`. Orientations of `U` and `W` orient
`V` subspace first (`Orientation.shortExact`), and orientations of `V` and `W` orient `U`
(`Orientation.shortExactLeft`). When the orientations are not chosen, as for the negative bundle
`ν⁻_C` of a critical submanifold of a Morse–Bott function, which need not be orientable, these
conventions are maps of *orientation lines*, the rank-one coefficient modules `o(V)` of the
functions on the orientations of `V` changing sign with the orientation
(`TauCeti.orientationLine`). This file constructs these maps and transports the laws of
subspace-first orientations to them.

**The transports.** For a commutative ring `R`, the bilinear map
(`TauCeti.orientationLineShortExact`)

`o(U) × o(W) → o(V)`

sends `(k, l)` to the function whose value at the subspace-first orientation of `o` and `p` is
`k o * l p` (`TauCeti.orientationLineShortExact_apply_shortExact`). It is well defined because
reversing `o` or `p` reverses both sides. For instance, the unstable manifold of a critical
submanifold `C` is oriented fibre first, `[T W^u(C)] = [ν⁻_C][TC]`, and this map is the
coefficient form of that convention, `o(ν⁻_C) ⊗ o(TC) → o(T W^u(C))`. In the other direction, the
bilinear map (`TauCeti.orientationLineShortExactLeft`)

`o(V) × o(W) → o(U)`

sends `(G, l)` to the function whose value at `o` is `G (shortExact o p) * l p` for any orientation
`p` of `W` (`TauCeti.orientationLineShortExactLeft_apply`). The quotient enters through `o(W)`
rather than its dual, through the identification `o(W)^∨ ≅ o(W)` given by the pairing
`(l, l') ↦ l p * l' p`, which does not depend on `p`; the two transports are inverse to each other
up to this pairing (`TauCeti.orientationLineShortExactLeft_orientationLineShortExact`,
`TauCeti.orientationLineShortExact_orientationLineShortExactLeft`). It is the coefficient form
of the orientation of a trajectory space cut out of an unstable manifold, such as the orientation
of `T𝓜(C, E)` by `[T W^u(C)] = [T𝓜(C, E)][ℝ_flow][ν⁻_E]` in
`TauCeti.LinearAlgebra.Orientation.BottBreaking`.

**The laws.** Transporting orientation lines along linear isomorphisms
(`LinearEquiv.orientationLineCongr`) and reindexings (`TauCeti.orientationLineCongrOfMap` for
`Orientation.reindex`), the laws of `TauCeti.LinearAlgebra.Orientation.ShortExact` become
identities of coefficient transports:

* the transport is natural for isomorphisms of short exact sequences
  (`TauCeti.orientationLineCongr_orientationLineShortExact`);
* for the split sequence `0 → U → U × W → W → 0` it is the coefficient form of the product
  orientation (`TauCeti.orientationLineShortExact_inl_snd_apply_prod`);
* it composes along towers `U' ⊆ U ⊆ V`, the quotients `B = U / U'` and `A = V / U` entering as
  the product `[B][A]` (`TauCeti.orientationLineShortExact_orientationLineShortExact`);
* the coefficient transport of a transverse fibre product `Q = X ×_T Y`
  (`TauCeti.orientationLineFiberProduct`) satisfies the convention
  `[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]` for the transport of `0 → Q → X × Y → T → 0`
  (`TauCeti.orientationLineShortExact_orientationLineFiberProduct`);
* over a surjection `α : X → T` with kernel `U`, the coefficient transport of the fibre product of
  `α` and any `β : Y → T` is the transport of the short exact sequence `0 → U → X ×_T Y → Y → 0`
  (`TauCeti.orientationLineFiberProduct_orientationLineShortExact`). For a broken Morse–Bott
  trajectory this is the coefficient form of the orientation of the broken stratum
  `𝓜(C, E) ×_E 𝓜(E, D)` as an extension of `𝓜(E, D)` by the fibre of the endpoint map of
  `𝓜(C, E)` (`Orientation.fiberProduct_endpointOfProdMapFst_snd_eq_shortExact`).

## Main definitions

* `TauCeti.orientationLineShortExact`: the coefficient transport `o(U) × o(W) → o(V)` of a short
  exact sequence.
* `TauCeti.orientationLineShortExactLeft`: the coefficient transport `o(V) × o(W) → o(U)`.

## Main results

* `TauCeti.orientationLineShortExact_apply_shortExact`,
  `TauCeti.orientationLineShortExactLeft_apply`: the values of the transports.
* `TauCeti.orientationLineShortExact_eq_orientationLineEquiv_symm_one`: generators go to a
  generator.
* `TauCeti.orientationLineShortExactLeft_orientationLineShortExact`,
  `TauCeti.orientationLineShortExact_orientationLineShortExactLeft`: the two transports are
  inverse up to the pairing of `o(W)` with itself.
* `TauCeti.orientationLineCongr_orientationLineShortExact`: naturality.
* `TauCeti.orientationLineShortExact_orientationLineShortExact`: composition along towers.
* `TauCeti.orientationLineShortExact_orientationLineFiberProduct`: the fibre product convention.
* `TauCeti.orientationLineFiberProduct_orientationLineShortExact`: the fibre product over a
  surjection.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, Section 6.2 (the orientation local systems of the negative
  bundles of a Morse–Bott function, and the orientations of its trajectory spaces).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

open Module LinearMap

namespace TauCeti

section ShortExact

variable {R : Type*} [CommRing R] {K U V W : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K U] [FiniteDimensional K W]
  {f : U →ₗ[K] V} {g : V →ₗ[K] W} {a c : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The middle term of a short exact sequence has the sum of the dimensions of the outer terms. -/
private theorem card_fin_add_eq_finrank (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (ha : finrank K U = a) (hc : finrank K W = c) :
    Fintype.card (Fin (a + c)) = finrank K V := by
  have := Module.Finite.of_exact hfg hg
  rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, ha, hc]

variable (R) in
/-- **The coefficient transport of a short exact sequence.** For a short exact sequence
`0 → U → V → W → 0`, the bilinear map `o(U) × o(W) → o(V)` of orientation lines sending `(k, l)`
to the function whose value at the subspace-first orientation of `o` and `p`
(`Orientation.shortExact`) is `k o * l p`
(`TauCeti.orientationLineShortExact_apply_shortExact`). -/
noncomputable def orientationLineShortExact (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (ha : finrank K U = a)
    (hc : finrank K W = c) :
    orientationLine R K U (Fin a) →ₗ[R] orientationLine R K W (Fin c) →ₗ[R]
      orientationLine R K V (Fin (a + c)) :=
  let o := (finBasisOfFinrankEq K U ha).orientation
  let p := (finBasisOfFinrankEq K W hc).orientation
  -- The transport of `(k, l)` is `k o * l p` times the generator with value `1` at the
  -- subspace-first orientation of `o` and `p`.
  let G := ((Orientation.shortExact hf hfg hg o p ha hc).orientationLineEquiv R
    (card_fin_add_eq_finrank hf hfg hg ha hc)).symm 1
  LinearMap.mk₂ R
    (fun k l ↦ ((k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p) • G)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

variable (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
  (ha : finrank K U = a) (hc : finrank K W = c)

/-- **The coefficient transport at a subspace-first orientation**: the transport of `(k, l)`
takes the value `k o * l p` at the subspace-first orientation of `o` and `p`. -/
@[simp]
theorem orientationLineShortExact_apply_shortExact (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExact R hf hfg hg ha hc k l : Orientation K V (Fin (a + c)) → R)
        (Orientation.shortExact hf hfg hg o p ha hc) =
      (k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p := by
  -- Each orientation is the reference orientation of the definition or its opposite, and
  -- reversing one of them reverses both sides.
  rcases (finBasisOfFinrankEq K U ha).orientation_eq_or_eq_neg o with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K W hc).orientation_eq_or_eq_neg p with rfl | rfl <;>
  simp [orientationLineShortExact]

/-- **The coefficient transport sends generators to a generator**: the elements with value `1` at
`o` and `p` go to the element with value `1` at the subspace-first orientation of `o` and `p`. -/
theorem orientationLineShortExact_eq_orientationLineEquiv_symm_one (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExact R hf hfg hg ha hc
        ((o.orientationLineEquiv R ((Fintype.card_fin _).trans ha.symm)).symm 1)
        ((p.orientationLineEquiv R ((Fintype.card_fin _).trans hc.symm)).symm 1) =
      ((Orientation.shortExact hf hfg hg o p ha hc).orientationLineEquiv R (by
        have := Module.Finite.of_exact hfg hg
        rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, ha, hc])).symm 1 :=
  orientationLine_ext (card_fin_add_eq_finrank hf hfg hg ha hc)
    (Orientation.shortExact hf hfg hg o p ha hc) (by simp)

variable (R) in
/-- **The coefficient transport to the subspace of a short exact sequence.** For a short exact
sequence `0 → U → V → W → 0`, the bilinear map `o(V) × o(W) → o(U)` of orientation lines sending
`(G, l)` to the function whose value at `o` is `G (shortExact o p) * l p`, for any orientation `p`
of `W` (`TauCeti.orientationLineShortExactLeft_apply`); equivalently, its value at the orientation
of `U` induced by orientations `ov` of `V` and `p` of `W` (`Orientation.shortExactLeft`) is
`G ov * l p` (`TauCeti.orientationLineShortExactLeft_apply_shortExactLeft`). -/
noncomputable def orientationLineShortExactLeft :
    orientationLine R K V (Fin (a + c)) →ₗ[R] orientationLine R K W (Fin c) →ₗ[R]
      orientationLine R K U (Fin a) :=
  let o := (finBasisOfFinrankEq K U ha).orientation
  let p := (finBasisOfFinrankEq K W hc).orientation
  -- The transport of `(G, l)` is `G (shortExact o p) * l p` times the generator with value `1`
  -- at `o`.
  let k := (o.orientationLineEquiv R ((Fintype.card_fin _).trans ha.symm)).symm 1
  LinearMap.mk₂ R
    (fun G l ↦ ((G : Orientation K V (Fin (a + c)) → R) (Orientation.shortExact hf hfg hg o p ha hc)
      * (l : Orientation K W (Fin c) → R) p) • k)
    (fun _ _ _ ↦ by simp [add_mul, add_smul])
    (fun _ _ _ ↦ by simp [mul_assoc, mul_smul])
    (fun _ _ _ ↦ by simp [mul_add, add_smul])
    (fun _ _ _ ↦ by simp [mul_left_comm, mul_smul])

/-- **The coefficient transport to the subspace**: the transport of `(G, l)` takes the value
`G (shortExact o p) * l p` at `o`, for every orientation `p` of the quotient. -/
theorem orientationLineShortExactLeft_apply (G : orientationLine R K V (Fin (a + c)))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExactLeft R hf hfg hg ha hc G l : Orientation K U (Fin a) → R) o =
      (G : Orientation K V (Fin (a + c)) → R) (Orientation.shortExact hf hfg hg o p ha hc) *
        (l : Orientation K W (Fin c) → R) p := by
  rcases (finBasisOfFinrankEq K U ha).orientation_eq_or_eq_neg o with rfl | rfl <;>
  rcases (finBasisOfFinrankEq K W hc).orientation_eq_or_eq_neg p with rfl | rfl <;>
  simp [orientationLineShortExactLeft]

/-- **The coefficient transport at an induced subspace orientation**: the transport of `(G, l)`
takes the value `G ov * l p` at the orientation of `U` induced by `ov` and `p`. -/
@[simp]
theorem orientationLineShortExactLeft_apply_shortExactLeft
    (G : orientationLine R K V (Fin (a + c))) (l : orientationLine R K W (Fin c))
    (ov : Orientation K V (Fin (a + c))) (p : Orientation K W (Fin c)) :
    (orientationLineShortExactLeft R hf hfg hg ha hc G l : Orientation K U (Fin a) → R)
        (Orientation.shortExactLeft hf hfg hg ha hc ov p) =
      (G : Orientation K V (Fin (a + c)) → R) ov * (l : Orientation K W (Fin c) → R) p := by
  rw [orientationLineShortExactLeft_apply hf hfg hg ha hc G l _ p,
    Orientation.shortExact_shortExactLeft]

/-- **Transporting to the subspace undoes transporting to the middle term**, up to the pairing
`(l, l') ↦ l p * l' p` of the orientation line of the quotient with itself, which does not depend
on the orientation `p`. -/
theorem orientationLineShortExactLeft_orientationLineShortExact
    (k : orientationLine R K U (Fin a)) (l l' : orientationLine R K W (Fin c))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExactLeft R hf hfg hg ha hc
        (orientationLineShortExact R hf hfg hg ha hc k l) l' =
      ((l : Orientation K W (Fin c) → R) p * (l' : Orientation K W (Fin c) → R) p) • k := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  refine orientationLine_ext ((Fintype.card_fin a).trans ha.symm) o ?_
  rw [orientationLineShortExactLeft_apply hf hfg hg ha hc _ _ o p,
    orientationLineShortExact_apply_shortExact]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Transporting to the middle term undoes transporting to the subspace**, up to the pairing
`(l, l') ↦ l p * l' p` of the orientation line of the quotient with itself, which does not depend
on the orientation `p`. -/
theorem orientationLineShortExact_orientationLineShortExactLeft
    (G : orientationLine R K V (Fin (a + c))) (l l' : orientationLine R K W (Fin c))
    (p : Orientation K W (Fin c)) :
    orientationLineShortExact R hf hfg hg ha hc
        (orientationLineShortExactLeft R hf hfg hg ha hc G l) l' =
      ((l : Orientation K W (Fin c) → R) p * (l' : Orientation K W (Fin c) → R) p) • G := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  refine orientationLine_ext (card_fin_add_eq_finrank hf hfg hg ha hc)
    (Orientation.shortExact hf hfg hg o p ha hc) ?_
  rw [orientationLineShortExact_apply_shortExact,
    orientationLineShortExactLeft_apply hf hfg hg ha hc _ _ o p]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Naturality of the coefficient transport.** If linear equivalences `U ≃ U'`, `V ≃ V'` and
`W ≃ W'` commute with the maps of two short exact sequences, then transporting along `V ≃ V'` the
coefficient transport of `(k, l)` gives the coefficient transport of the transports of `k` and `l`
(`Orientation.map_shortExact`). -/
theorem orientationLineCongr_orientationLineShortExact {U' V' W' : Type*} [AddCommGroup U']
    [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    [FiniteDimensional K U'] [FiniteDimensional K W'] {f' : U' →ₗ[K] V'} {g' : V' →ₗ[K] W'}
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (eU : U ≃ₗ[K] U') (eV : V ≃ₗ[K] V') (eW : W ≃ₗ[K] W')
    (h₁ : f' ∘ₗ eU = eV ∘ₗ f) (h₂ : g' ∘ₗ eV = eW ∘ₗ g) (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) :
    eV.orientationLineCongr R (orientationLineShortExact R hf hfg hg ha hc k l) =
      orientationLineShortExact R hf' hfg' hg' (eU.finrank_eq.symm.trans ha)
        (eW.finrank_eq.symm.trans hc) (eU.orientationLineCongr R k)
        (eW.orientationLineCongr R l) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  obtain ⟨p⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  refine orientationLine_ext (card_fin_add_eq_finrank hf' hfg' hg' (eU.finrank_eq.symm.trans ha)
    (eW.finrank_eq.symm.trans hc)) (Orientation.map _ eV (Orientation.shortExact hf hfg hg o p ha
      hc)) ?_
  rw [LinearEquiv.orientationLineCongr_apply_map, Orientation.map_shortExact hf hfg hg ha hc hf'
    hfg' hg' eU eV eW h₁ h₂, orientationLineShortExact_apply_shortExact,
    orientationLineShortExact_apply_shortExact, LinearEquiv.orientationLineCongr_apply_map,
    LinearEquiv.orientationLineCongr_apply_map]

/-- **The coefficient transport of a split sequence**: for `0 → U → U × W → W → 0`, the transport
of `(k, l)` takes the value `k o * l p` at the product orientation of `o` and `p`
(`Orientation.shortExact_inl_snd`). It is the coefficient form of the product orientation. -/
@[simp]
theorem orientationLineShortExact_inl_snd_apply_prod (k : orientationLine R K U (Fin a))
    (l : orientationLine R K W (Fin c)) (o : Orientation K U (Fin a))
    (p : Orientation K W (Fin c)) :
    (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := U) (M₂ := W))
        Function.Exact.inl_snd LinearMap.snd_surjective ha hc k l :
          Orientation K (U × W) (Fin (a + c)) → R) (Orientation.prod o p ha hc) =
      (k : Orientation K U (Fin a) → R) o * (l : Orientation K W (Fin c) → R) p := by
  rw [← Orientation.shortExact_inl_snd, orientationLineShortExact_apply_shortExact]

end ShortExact

/-! ### Towers -/

section Tower

variable {R : Type*} [CommRing R] {K U' U V B A : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup U'] [Module K U'] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A]
  [FiniteDimensional K U'] [FiniteDimensional K U] [FiniteDimensional K V]
  [FiniteDimensional K B] [FiniteDimensional K A]
  {f' : U' →ₗ[K] U} {g' : U →ₗ[K] B} {f : U →ₗ[K] V} {g : V →ₗ[K] A} {h : V →ₗ[K] B}
  {a b c : ℕ}

/-- **The coefficient transports compose along towers.** Let `0 → U' → U → B → 0` and
`0 → U → V → A → 0` be short exact, and let `h : V → B` extend `g' : U → B` along `f`, so that
`0 → U' → V → B × A → 0` is short exact with quotient map `v ↦ (h v, g v)`. Transporting
`(k, l)` to `U` and then `(·, m)` to `V` gives, up to the reindexing of `a + b + c` as
`a + (b + c)`, the transport of `k` and of the product transport of `(l, m)` along the collapsed
sequence (`Orientation.shortExact_shortExact`). -/
theorem orientationLineShortExact_orientationLineShortExact (hf' : Function.Injective f')
    (hfg' : Function.Exact f' g') (hg' : Function.Surjective g') (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (hhf : h ∘ₗ f = g')
    (ha : finrank K U' = a) (hb : finrank K B = b) (hc : finrank K A = c)
    (hab : finrank K U = a + b) (k : orientationLine R K U' (Fin a))
    (l : orientationLine R K B (Fin b)) (m : orientationLine R K A (Fin c)) :
    orientationLineShortExact R hf hfg hg hab hc
        (orientationLineShortExact R hf' hfg' hg' ha hb k l) m =
      orientationLineCongrOfMap R (Orientation.reindex K V (finCongr (add_assoc a b c).symm))
        (Orientation.reindex_neg _) (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc,
          add_assoc])
        (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc])
        (orientationLineShortExact R (f := f ∘ₗ f') (g := h.prod g)
          (LinearMap.injective_comp hf hf') (hfg'.comp_prod hfg hhf)
          (LinearMap.surjective_prod_of_comp_eq_zero hfg.linearMap_comp_eq_zero (hhf ▸ hg') hg)
          ha (by rw [finrank_prod, hb, hc]) k
          (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := B) (M₂ := A))
            Function.Exact.inl_snd LinearMap.snd_surjective hb hc l m)) := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin a).trans ha.symm)
  obtain ⟨p⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin b).trans hb.symm)
  obtain ⟨q⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin c).trans hc.symm)
  -- Evaluate both sides at the orientation of `V` induced along the tower.
  refine orientationLine_ext (by rw [Fintype.card_fin, hfg.finrank_eq_add hf hg, hab, hc])
    (Orientation.shortExact hf hfg hg (Orientation.shortExact hf' hfg' hg' o p ha hb) q hab hc) ?_
  rw [orientationLineShortExact_apply_shortExact, orientationLineShortExact_apply_shortExact,
    Orientation.shortExact_shortExact hf' hfg' hg' hf hfg hg hhf,
    orientationLineCongrOfMap_apply_map, orientationLineShortExact_apply_shortExact,
    orientationLineShortExact_inl_snd_apply_prod, mul_assoc]

end Tower

/-! ### Fibre products -/

section FiberProduct

variable {R : Type*} [CommRing R] {K X Y T : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup T] [Module K T] [FiniteDimensional K X] [FiniteDimensional K Y]
  [FiniteDimensional K T] {α : X →ₗ[K] T} {β : Y →ₗ[K] T} {x y t q : ℕ}

/-- **The defining identity of the coefficient transport of a fibre product.** For transverse
`α : X → T` and `β : Y → T` with fibre product `Q`, transporting the fibre product transport of
`(g, k, l)` and `k'` along `0 → Q → X × Y → T → 0` gives `(-1) ^ (dim Y · dim T)` times
`k ot * k' ot` times the product transport of `(g, l)`, reindexed from `x + y` to `q + t`, for
any orientation `ot` of `T`. This is the coefficient form of the convention
`[X][Y] = (-1) ^ (dim Y · dim T) [Q][T]` (`Orientation.shortExact_fiberProduct`). -/
theorem orientationLineShortExact_orientationLineFiberProduct
    (h : Function.Surjective (α.coprod (-β))) (hx : finrank K X = x) (hy : finrank K Y = y)
    (ht : finrank K T = t) (hq : q + t = x + y)
    (g : orientationLine R K X (Fin x)) (k k' : orientationLine R K T (Fin t))
    (l : orientationLine R K Y (Fin y)) (ot : Orientation K T (Fin t)) :
    orientationLineShortExact R (Submodule.injective_subtype _) (exact_subtype_ker_map _) h
        (finrank_ker_coprod_neg h hx hy ht hq) ht
        (orientationLineFiberProduct R h hx hy ht hq g k l) k' =
      ((-1 : R) ^ (y * t) * (k : Orientation K T (Fin t) → R) ot *
          (k' : Orientation K T (Fin t) → R) ot) •
        orientationLineCongrOfMap R (Orientation.reindex K (X × Y) (finCongr hq.symm))
          (Orientation.reindex_neg _) (by rw [Fintype.card_fin, finrank_prod, hx, hy])
          (by rw [Fintype.card_fin, finrank_prod, hx, hy, hq])
          (orientationLineShortExact R (LinearMap.inl_injective (R := K) (M := X) (M₂ := Y))
            Function.Exact.inl_snd LinearMap.snd_surjective hx hy g l) := by
  obtain ⟨ox⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin x).trans hx.symm)
  obtain ⟨oy⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin y).trans hy.symm)
  -- Evaluate both sides at `[Q][T]` for the fibre product orientation `[Q]` of `ox`, `oy` and
  -- `ot`, which is the reindexed `(-1) ^ (dim Y · dim T) [X][Y]`.
  refine orientationLine_ext (by rw [Fintype.card_fin, finrank_prod, hx, hy, hq])
    (Orientation.shortExact (Submodule.injective_subtype _) (exact_subtype_ker_map _) h
      (Orientation.fiberProduct h ox oy ot hx hy ht hq) ot (finrank_ker_coprod_neg h hx hy ht hq)
      ht) ?_
  rw [orientationLineShortExact_apply_shortExact, orientationLineFiberProduct_apply_fiberProduct,
    Orientation.shortExact_fiberProduct]
  simp only [SetLike.val_smul, Pi.smul_apply, orientationLineCongrOfMap_apply_map,
    orientationLine_apply_neg_one_pow_smul, orientationLineShortExact_inl_snd_apply_prod,
    smul_eq_mul]
  -- The two signs `(-1) ^ (y * t)` cancel.
  have hs : (-1 : R) ^ (y * t) * (-1) ^ (y * t) = 1 := by
    rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
  linear_combination -((g : Orientation K X (Fin x) → R) ox * (k : Orientation K T (Fin t) → R) ot *
    (l : Orientation K Y (Fin y) → R) oy * (k' : Orientation K T (Fin t) → R) ot) * hs

end FiberProduct

/-! ### The fibre product over a surjection -/

section Surjection

variable {R : Type*} [CommRing R] {K U X Y T : Type*} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup T] [Module K T] [FiniteDimensional K U]
  [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K T]
  {f : U →ₗ[K] X} {α : X →ₗ[K] T} {u y t : ℕ}

/-- **The coefficient transport of a fibre product over a surjection.** Let `0 → U → X → T → 0`
be short exact, with quotient map `α`. For every `β : Y → T`, the fibre product `Q = X ×_T Y` sits
in the short exact sequence `0 → U → Q → Y → 0`, with maps `u ↦ (f u, 0)` and `(ξ, η) ↦ η`. The
coefficient transport of the fibre product of `α` and `β`, applied to the transport of `(k, m)`
to `X`, to `n` and to `l`, is `m ot * n ot` times the transport of `(k, l)` along this sequence, for
any orientation `ot` of `T` (`Orientation.fiberProduct_shortExact_eq_shortExact`). -/
theorem orientationLineFiberProduct_orientationLineShortExact (β : Y →ₗ[K] T)
    (hf : Function.Injective f) (hfα : Function.Exact f α) (hα : Function.Surjective α)
    (hu : finrank K U = u) (hy : finrank K Y = y) (ht : finrank K T = t)
    (k : orientationLine R K U (Fin u)) (m n : orientationLine R K T (Fin t))
    (l : orientationLine R K Y (Fin y)) (ot : Orientation K T (Fin t)) :
    orientationLineFiberProduct R (surjective_coprod_of_surjective_left (-β) hα)
        (hfα.finrank_eq_add hf hα ▸ by rw [hu, ht]) hy ht (add_right_comm u y t)
        (orientationLineShortExact R hf hfα hα hu ht k m) n l =
      ((m : Orientation K T (Fin t) → R) ot * (n : Orientation K T (Fin t) → R) ot) •
        orientationLineShortExact R
          (fiberProductInlOfComp_injective β hfα.linearMap_comp_eq_zero hf)
          (exact_fiberProductInlOfComp β hfα) (surjective_snd_comp_subtype_ker_coprod_neg β hα)
          hu hy k l := by
  obtain ⟨o⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin u).trans hu.symm)
  obtain ⟨p⟩ := Orientation.nonempty_of_card_eq_finrank ((Fintype.card_fin y).trans hy.symm)
  have hQ : finrank K (ker (α.coprod (-β))) = u + y := by
    rw [(exact_fiberProductInlOfComp β hfα).finrank_eq_add
      (fiberProductInlOfComp_injective β hfα.linearMap_comp_eq_zero hf)
      (surjective_snd_comp_subtype_ker_coprod_neg β hα), hu, hy]
  -- Evaluate both sides at the extension orientation `[U][Y]`, which is the fibre product
  -- orientation of `[U][T]`, `[Y]` and `[T]`.
  refine orientationLine_ext ((Fintype.card_fin _).trans hQ.symm)
    (Orientation.shortExact (fiberProductInlOfComp_injective β hfα.linearMap_comp_eq_zero hf)
      (exact_fiberProductInlOfComp β hfα) (surjective_snd_comp_subtype_ker_coprod_neg β hα) o p hu
      hy) ?_
  conv_lhs => rw [← Orientation.fiberProduct_shortExact_eq_shortExact β hf hfα hα o p ot hu hy ht]
  rw [orientationLineFiberProduct_apply_fiberProduct, orientationLineShortExact_apply_shortExact]
  simp only [SetLike.val_smul, Pi.smul_apply, orientationLineShortExact_apply_shortExact,
    smul_eq_mul]
  ring

end Surjection

end TauCeti
