/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Projectivization.Collinear

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Projectivization.Independence
import TauCeti.LinearAlgebra.Projectivization.Independence

/-!
# Line preservation in projective space

`Projectivization.PreservesLines` expresses preservation and reflection of incidence with
the span of two projective points. `Projectivization.preservesLines_map` proves this property
for the projective map of an injective semilinear map over a surjective scalar homomorphism.
The equivalence `LinearEquiv.mapProjectivization` supplies bijectivity and the composition
and inverse laws when the inducing semilinear map is an equivalence.

This file also records that line-preserving maps are closed under identity, composition, and
inverses of bijections, that every line-preserving map is injective, and that it preserves and
reflects collinearity of triples. On arbitrary nonzero representatives, it exports
`PreservesLines.mem_span_pair_iff`, `PreservesLines.linearIndependent_pair_iff`,
`PreservesLines.linearIndependent_triple_iff`, `PreservesLines.exists_mk_eq_and_mk_add_eq`, and
`PreservesLines.surjective_ringHom`.
-/

public section

namespace Projectivization

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- A map `f` preserves lines if it preserves and reflects membership in the span of two
projective points, including when those two points coincide. -/
def PreservesLines (f : Projectivization K V → Projectivization L W) : Prop :=
  ∀ x y z, z.rep ∈ Submodule.span K {x.rep, y.rep} ↔
    (f z).rep ∈ Submodule.span L {(f x).rep, (f y).rep}

/-- Line preservation of `f` can be tested using inclusions of the one-dimensional
submodules, without choosing representatives. This is not a simp lemma so that
simp leaves the named predicate `PreservesLines` intact. -/
theorem preservesLines_iff {f : Projectivization K V → Projectivization L W} :
    PreservesLines f ↔ ∀ x y z, z.submodule ≤ x.submodule ⊔ y.submodule ↔
      (f z).submodule ≤ (f x).submodule ⊔ (f y).submodule := by
  exact forall_congr' fun x => forall_congr' fun y => forall_congr' fun z =>
    iff_congr (rep_mem_span_pair_iff_submodule_le x y z)
      (rep_mem_span_pair_iff_submodule_le (f x) (f y) (f z))

/-- The projective map induced by an injective semilinear map `f` over a surjective
scalar homomorphism `σ` preserves lines. -/
theorem preservesLines_map {σ : K →+* L} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) : PreservesLines (map f hf) := by
  rw [preservesLines_iff]
  intro x y z
  have hmap :
      z.submodule.map f ≤ (x.submodule ⊔ y.submodule).map f ↔
        z.submodule ≤ x.submodule ⊔ y.submodule :=
    Submodule.map_le_map_iff_of_injective hf _ _
  simpa only [submodule_map, Submodule.map_sup] using hmap.symm

/-- The projective equivalence induced by a semilinear equivalence preserves lines. -/
theorem preservesLines_mapProjectivization {σ : K →+* L} {σi : L →+* K}
    [RingHomInvPair σ σi] [RingHomInvPair σi σ]
    (e : V ≃ₛₗ[σ] W) : PreservesLines e.mapProjectivization := by
  rw [funext (LinearEquiv.mapProjectivization_apply e)]
  exact preservesLines_map (e : V →ₛₗ[σ] W) e.injective

omit L W [DivisionRing L] [AddCommGroup W] [Module L W] in
/-- The identity map on a projective space preserves lines. -/
@[simp]
theorem preservesLines_id :
    PreservesLines (id : Projectivization K V → Projectivization K V) :=
  fun _ _ _ ↦ Iff.rfl

/-- A composition of line-preserving maps preserves lines. -/
theorem PreservesLines.comp {M U : Type*} [DivisionRing M] [AddCommGroup U] [Module M U]
    {g : Projectivization L W → Projectivization M U}
    {f : Projectivization K V → Projectivization L W}
    (hg : PreservesLines g) (hf : PreservesLines f) : PreservesLines (g ∘ f) :=
  fun x y z ↦ (hf x y z).trans (hg (f x) (f y) (f z))

/-- The inverse of a line-preserving bijection preserves lines. -/
theorem PreservesLines.symm {f : Projectivization K V ≃ Projectivization L W}
    (hf : PreservesLines f) : PreservesLines f.symm := fun x y z ↦ by
  simpa only [Equiv.apply_symm_apply] using (hf (f.symm x) (f.symm y) (f.symm z)).symm

/-- The inverse of a bijection preserves lines exactly when the bijection itself does. -/
@[simp]
theorem preservesLines_symm {f : Projectivization K V ≃ Projectivization L W} :
    PreservesLines f.symm ↔ PreservesLines f :=
  ⟨fun h ↦ by simpa only [Equiv.symm_symm] using h.symm, PreservesLines.symm⟩

/-- Every line-preserving map of projective spaces is injective. -/
theorem PreservesLines.injective {f : Projectivization K V → Projectivization L W}
    (hf : PreservesLines f) : Function.Injective f := fun x y hxy ↦ by
  have h := hf y y x
  simp only [Set.pair_eq_singleton, rep_mem_span_rep_iff] at h
  exact h.2 hxy

/-- A line-preserving map preserves and reflects collinearity of triples. -/
theorem PreservesLines.isCollinear_triple_iff {f : Projectivization K V → Projectivization L W}
    (hf : PreservesLines f) (x y z : Projectivization K V) :
    IsCollinear {f x, f y, f z} ↔ IsCollinear {x, y, z} := by
  by_cases hxy : x = y
  · subst hxy
    simp [isCollinear_pair]
  rw [isCollinear_triple_iff_submodule_le_sup (hf.injective.ne hxy),
    isCollinear_triple_iff_submodule_le_sup hxy]
  exact ((preservesLines_iff.1 hf) x y z).symm

/-- On arbitrary nonzero representatives, a line-preserving map preserves and reflects membership
in the span of two vectors. -/
theorem PreservesLines.mem_span_pair_iff {f : Projectivization K V → Projectivization L W}
    (hf : PreservesLines f) {u v w : V} {hu : u ≠ 0} {hv : v ≠ 0} {hw : w ≠ 0}
    {u' v' w' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0} {hw' : w' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u hu)) (hfv : mk L v' hv' = f (mk K v hv))
    (hfw : mk L w' hw' = f (mk K w hw)) :
    w' ∈ Submodule.span L {u', v'} ↔ w ∈ Submodule.span K {u, v} := by
  have h := (preservesLines_iff.1 hf) (mk K u hu) (mk K v hv) (mk K w hw)
  rw [← hfu, ← hfv, ← hfw] at h
  simp only [submodule_mk, ← Submodule.span_union, Set.singleton_union,
    Submodule.span_singleton_le_iff_mem] at h
  exact h.symm

/-- On arbitrary nonzero representatives, a line-preserving map preserves and reflects linear
independence of pairs. -/
theorem PreservesLines.linearIndependent_pair_iff
    {f : Projectivization K V → Projectivization L W} (hf : PreservesLines f)
    {u v : V} {hu : u ≠ 0} {hv : v ≠ 0} {u' v' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u hu)) (hfv : mk L v' hv' = f (mk K v hv)) :
    LinearIndependent L ![u', v'] ↔ LinearIndependent K ![u, v] := by
  rw [← independent_mk_iff_LinearIndependent hu' hv', independent_pair_iff_ne, hfu, hfv,
    hf.injective.ne_iff, ← independent_pair_iff_ne, independent_mk_iff_LinearIndependent hu hv]

/-- On arbitrary nonzero representatives, a line-preserving map preserves and reflects linear
independence of triples. -/
theorem PreservesLines.linearIndependent_triple_iff
    {f : Projectivization K V → Projectivization L W} (hf : PreservesLines f)
    {u v w : V} {hu : u ≠ 0} {hv : v ≠ 0} {hw : w ≠ 0}
    {u' v' w' : W} {hu' : u' ≠ 0} {hv' : v' ≠ 0} {hw' : w' ≠ 0}
    (hfu : mk L u' hu' = f (mk K u hu)) (hfv : mk L v' hv' = f (mk K v hv))
    (hfw : mk L w' hw' = f (mk K w hw)) :
    LinearIndependent L ![u', v', w'] ↔ LinearIndependent K ![u, v, w] := by
  rw [linearIndependent_iff_not_isCollinear_mk hu' hv' hw', hfu, hfv, hfw,
    hf.isCollinear_triple_iff, ← linearIndependent_iff_not_isCollinear_mk hu hv hw]

/-- Given a linearly independent pair `a, b` and a representative `a'` of `f [a]` under a
line-preserving map `f`, there is a representative `b'` of `f [b]` such that `a' + b'` represents
`f [a + b]`. -/
theorem PreservesLines.exists_mk_eq_and_mk_add_eq
    {f : Projectivization K V → Projectivization L W} (hf : PreservesLines f)
    {a b : V} (hab : LinearIndependent K ![a, b])
    {a' : W} (ha' : a' ≠ 0) (hfa : mk L a' ha' = f (mk K a (hab.ne_zero 0))) :
    ∃ (b' : W) (hb' : b' ≠ 0) (hab' : a' + b' ≠ 0),
      mk L b' hb' = f (mk K b (hab.ne_zero 1)) ∧
      mk L (a' + b') hab' =
        f (mk K (a + b) ((LinearIndependent.pair_add_right_iff.2 hab).ne_zero 1)) := by
  have ha : a ≠ 0 := hab.ne_zero 0
  have hb : b ≠ 0 := hab.ne_zero 1
  have hab0 : a + b ≠ 0 := (LinearIndependent.pair_add_right_iff.2 hab).ne_zero 1
  have hinj := injective_mk_pair_add hab
  have hcol : IsCollinear {f (mk K a ha), f (mk K b hb), f (mk K (a + b) hab0)} :=
    (hf.isCollinear_triple_iff _ _ _).2
      (isCollinear_mk_of_smul_add_smul_eq ha hb hab0 1 1 (by simp))
  obtain ⟨w, hw, hw', hwb, hwab⟩ := exists_mk_eq_and_mk_rep_add_eq hcol
    (hf.injective.ne (hinj.ne (by decide : (0 : Fin 3) ≠ 1)))
    (hf.injective.ne (hinj.ne (by decide : (0 : Fin 3) ≠ 2)))
    (hf.injective.ne (hinj.ne (by decide : (1 : Fin 3) ≠ 2)))
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ _ ha' _).1 (hfa.trans (mk_rep (f (mk K a ha))).symm)
  have hsum : a' + (c : L) • w = (c : L) • ((f (mk K a ha)).rep + w) := by
    rw [smul_add, ← hc, Units.smul_def]
  refine ⟨(c : L) • w, smul_ne_zero c.ne_zero hw,
    hsum ▸ smul_ne_zero c.ne_zero hw', ?_, ?_⟩
  · exact ((mk_eq_mk_iff L _ _ _ hw).2 ⟨c, rfl⟩).trans hwb
  · rw [← hwab]
    exact (mk_eq_mk_iff L _ _ _ hw').2 ⟨c, hsum.symm⟩

/-- If an injective semilinear map `S : V →ₛₗ[σ] W` on a space of rank greater than `1` induces a
surjective line-preserving map on projective spaces, then the scalar homomorphism `σ` is
surjective. -/
theorem PreservesLines.surjective_ringHom {σ : K →+* L} {S : V →ₛₗ[σ] W}
    (hS : Function.Injective S) (hf : PreservesLines (map S hS))
    (hV : 1 < Module.rank K V) (hsurj : Function.Surjective (map S hS)) :
    Function.Surjective σ := by
  have hV_nt : Nontrivial V := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hV)
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  obtain ⟨v, huv⟩ := exists_linearIndependent_pair_of_one_lt_rank hV hu
  have hS_mk : ∀ {x : V} (hx : x ≠ 0),
      mk L (S x) (map_zero S ▸ hS.ne hx) = map S hS (mk K x hx) := fun hx ↦ (map_mk S hS _ hx).symm
  have hli : LinearIndependent L ![S u, S v] :=
    (hf.linearIndependent_pair_iff (hS_mk (huv.ne_zero 0)) (hS_mk (huv.ne_zero 1))).2 huv
  intro b
  have hne : S u + b • S v ≠ 0 := fun h0 ↦
    one_ne_zero (hli.eq_of_pair (s := 1) (t := b) (s' := 0) (t' := 0) (by simpa using h0)).1
  obtain ⟨x, hx⟩ := hsurj (mk L (S u + b • S v) hne)
  have hwx : mk L (S x.rep) (map_zero S ▸ hS.ne x.rep_ne_zero) = mk L (S u + b • S v) hne := by
    rw [hS_mk x.rep_ne_zero, mk_rep, hx]
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff L _ _ _ _).1 hwx
  have hw_mem : x.rep ∈ Submodule.span K {u, v} :=
    (hf.mem_span_pair_iff (hS_mk (huv.ne_zero 0)) (hS_mk (huv.ne_zero 1))
      (hS_mk x.rep_ne_zero)).1
      (Submodule.mem_span_pair.2 ⟨(c : L), (c : L) * b, by
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [← smul_smul, ← smul_add, ← Units.smul_def, hc]⟩)
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.1 hw_mem
  have heq : σ r • S u + σ s • S v = (c : L) • S u + ((c : L) * b) • S v := by
    rw [← map_smulₛₗ, ← map_smulₛₗ, ← map_add, hrs, ← hc, Units.smul_def, smul_add, smul_smul]
  obtain ⟨hr, hs⟩ := hli.eq_of_pair heq
  exact ⟨r⁻¹ * s, by rw [map_mul, map_inv₀, hr, hs, inv_mul_cancel_left₀ c.ne_zero]⟩

end Projectivization
