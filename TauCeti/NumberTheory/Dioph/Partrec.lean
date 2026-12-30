/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.NumberTheory.Dioph
import TauCeti.NumberTheory.Dioph.Beta
import TauCeti.NumberTheory.Dioph.BoundedForall

/-!
# Partial recursive functions have Diophantine graphs

Every partial recursive function `f : ℕ →. ℕ` has a Diophantine graph
(`Nat.Partrec.dioph_graph`). The proof follows the inductive definition of `Nat.Partrec`:

* the initial functions (`zero`, `succ`, `left`, `right`) are handled directly using
  `Dioph.unpair_left_dioph` and `Dioph.unpair_right_dioph`;
* pairing and composition use existential projection (`Dioph.vec_ex1_dioph`);
* primitive recursion codes the sequence of intermediate values with Gödel's β-function
  (`Dioph.beta_dioph`, `Nat.exists_beta_eq`) and enforces every transition step with bounded
  universal closure (`Dioph.vec_forall_lt_dioph`);
* minimization `Nat.rfind` states that `f (pair a y)` returns `0` and that for every `k < y`
  there exists `m` with `m + 1 ∈ f (pair a k)`, certifying that all earlier evaluations are
  defined and nonzero.

Since the `Encodable` coding of `Fin n → ℕ` is Diophantine (`Dioph.encode_finArrow_dioph`), this
lifts to `Partrec.diophPFun` for any partial recursive `f : (Fin n → ℕ) →. ℕ`, and taking domains
gives `REPred.dioph`: every recursively enumerable subset of `Fin n → ℕ` is Diophantine.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §6,
  Theorem 6.1 (total positive-integer recursive functions) and §8, Theorem 8.1.
-/

public section

open Vector3

open scoped Dioph Vector3

private def precAux (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | n + 1 => precAux f g a n >>= fun i => g (Nat.pair a (Nat.pair n i))

private theorem precAux_eq_natRec (f g : ℕ →. ℕ) (a n : ℕ) :
    precAux f g a n =
      Nat.rec (motive := fun _ => Part ℕ) (f a)
        (fun k IH => IH >>= fun i => g (Nat.pair a (Nat.pair k i))) n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [precAux, ih]

private theorem mem_prec_iff_exists_beta {f g : ℕ →. ℕ} {a n y : ℕ} :
    y ∈ precAux f g a n ↔
      ∃ u : ℕ, Nat.beta u 0 ∈ f a ∧
        (∀ k < n, Nat.beta u (k + 1) ∈ g (Nat.pair a (Nat.pair k (Nat.beta u k)))) ∧
        Nat.beta u n = y := by
  constructor
  · intro hy
    have hfin : ∀ m (z : ℕ), z ∈ precAux f g a m →
        ∃ s : Fin (m + 1) → ℕ, s 0 ∈ f a ∧
          (∀ k : Fin m, s k.succ ∈ g (Nat.pair a (Nat.pair k.val (s k.castSucc)))) ∧
          s (Fin.last m) = z := by
      intro m
      induction m with
      | zero =>
        intro z hz
        exact ⟨fun _ => z, hz, fun k => k.elim0, rfl⟩
      | succ m ih =>
        intro z hz
        obtain ⟨i, hi, hgi⟩ := Part.mem_bind_iff.1 hz
        obtain ⟨s, hs0, hstep, hslast⟩ := ih i hi
        refine ⟨Fin.snoc s z, ?_, ?_, by simp⟩
        · simpa [Fin.snoc_castSucc] using hs0
        · intro k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp only [Fin.succ_last, Fin.snoc_last, Fin.val_last, Fin.snoc_castSucc, hslast]
            exact hgi
          · simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.val_castSucc]
            exact hstep j
    obtain ⟨s, hs0, hstep, hslast⟩ := hfin n y hy
    obtain ⟨u, hu⟩ := Nat.exists_beta_eq s
    refine ⟨u, ?_, ?_, ?_⟩
    · have h0 : Nat.beta u 0 = s 0 := hu 0
      rwa [h0]
    · intro k hk
      have h1 : Nat.beta u (k + 1) = s ⟨k + 1, by omega⟩ := hu ⟨k + 1, by omega⟩
      have h0 : Nat.beta u k = s ⟨k, by omega⟩ := hu ⟨k, by omega⟩
      simpa [h0, h1] using hstep ⟨k, hk⟩
    · simpa using (hu (Fin.last n)).trans hslast
  · rintro ⟨u, hu0, hstep, hun⟩
    suffices h : ∀ k ≤ n, Nat.beta u k ∈ precAux f g a k by
      simpa [hun] using h n le_rfl
    intro k hk
    induction k with
    | zero => exact hu0
    | succ k ih =>
      exact Part.mem_bind_iff.2 ⟨Nat.beta u k, ih (by omega), hstep k (by omega)⟩

private theorem mem_rfind_eq_zero_iff {f : ℕ →. ℕ} {a y : ℕ} :
    y ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) ↔
      0 ∈ f (Nat.pair a y) ∧ ∀ k < y, ∃ m, m + 1 ∈ f (Nat.pair a k) := by
  have hm := @Nat.mem_rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair a n)) y
  refine hm.trans (and_congr ?_ (forall₂_congr fun k _ => ?_))
  -- Expose `Functor.map` on `Part` as `Part.map` so `Part.mem_map_iff` matches.
  · change true ∈ Part.map (fun m => decide (m = 0)) (f (Nat.pair a y)) ↔ 0 ∈ f (Nat.pair a y)
    simp only [Part.mem_map_iff, decide_eq_true_eq]
    exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨0, h, rfl⟩⟩
  · change false ∈ Part.map (fun m => decide (m = 0)) (f (Nat.pair a k)) ↔
      ∃ m, m + 1 ∈ f (Nat.pair a k)
    simp only [Part.mem_map_iff, decide_eq_false_iff_not]
    constructor
    · rintro ⟨m, hmk, hne⟩
      exact ⟨m - 1, by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]⟩
    · rintro ⟨m, hmk⟩
      exact ⟨m + 1, hmk, Nat.succ_ne_zero m⟩

private theorem dioph_graph_pair {f g : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)})
    (ihg : Dioph {v : Vector3 ℕ 2 | v &0 ∈ g (v &1)}) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ (Nat.pair <$> f (v &1) <*> g (v &1))} := by
  have hf' : Dioph {v : Vector3 ℕ 4 | v &1 ∈ f (v &3)} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ f x) (D&1) (D&3) ihf
  have hg' : Dioph {v : Vector3 ℕ 4 | v &0 ∈ g (v &3)} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ g x) (D&0) (D&3) ihg
  have hpair : Dioph {v : Vector3 ℕ 4 | Nat.pair (v &1) (v &0) = v &2} :=
    Dioph.pair_dioph (D&1) (D&0) D= D&2
  refine ((D∃) 2 <| (D∃) 3 (hf' D∧ hg' D∧ hpair)).ext fun v => ?_
  -- Unfold `Vector3` membership and `Part.seq` into `Part.bind`/`Part.map`.
  change (∃ a b, a ∈ f (v &1) ∧ b ∈ g (v &1) ∧ Nat.pair a b = v &0) ↔
    v &0 ∈ Part.bind (f (v &1)) (fun a => Part.map (Nat.pair a) (g (v &1)))
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  exact exists_congr fun a => by
    constructor
    · rintro ⟨b, ha, hb, hab⟩; exact ⟨ha, b, hb, hab⟩
    · rintro ⟨ha, b, hb, hab⟩; exact ⟨b, ha, hb, hab⟩

private theorem dioph_graph_comp {f g : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)})
    (ihg : Dioph {v : Vector3 ℕ 2 | v &0 ∈ g (v &1)}) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ (g (v &1) >>= f)} := by
  have hg' : Dioph {v : Vector3 ℕ 3 | v &0 ∈ g (v &2)} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ g x) (D&0) (D&2) ihg
  have hf' : Dioph {v : Vector3 ℕ 3 | v &1 ∈ f (v &0)} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ f x) (D&1) (D&0) ihf
  refine ((D∃) 2 (hg' D∧ hf')).ext fun v => ?_
  -- Unfold `Vector3` membership produced by `D∃` and `D∧`.
  change (∃ b, b ∈ g (v &1) ∧ v &0 ∈ f b) ↔ v &0 ∈ (g (v &1) >>= f)
  exact Part.mem_bind_iff.symm

private theorem dioph_graph_prec {f g : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)})
    (ihg : Dioph {v : Vector3 ℕ 2 | v &0 ∈ g (v &1)}) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ precAux f g (v &1).unpair.1 (v &1).unpair.2} := by
  have dA3 : Dioph.DiophFn fun v : Vector3 ℕ 3 => (v &2).unpair.1 :=
    Dioph.unpair_left_dioph (D&2)
  have dN3 : Dioph.DiophFn fun v : Vector3 ℕ 3 => (v &2).unpair.2 :=
    Dioph.unpair_right_dioph (D&2)
  have dA4 : Dioph.DiophFn fun v : Vector3 ℕ 4 => (v &3).unpair.1 :=
    Dioph.unpair_left_dioph (D&3)
  have dB0 : Dioph.DiophFn fun v : Vector3 ℕ 3 => Nat.beta (v &0) 0 :=
    Dioph.beta_dioph (D&0) (D.0)
  have dB1 : Dioph.DiophFn fun v : Vector3 ℕ 4 => Nat.beta (v &1) (v &0) :=
    Dioph.beta_dioph (D&1) (D&0)
  have dB1s : Dioph.DiophFn fun v : Vector3 ℕ 4 => Nat.beta (v &1) (v &0 + 1) :=
    Dioph.beta_dioph (D&1) (D&0 D+ D.1)
  have dArg : Dioph.DiophFn fun v : Vector3 ℕ 4 =>
      Nat.pair (v &3).unpair.1 (Nat.pair (v &0) (Nat.beta (v &1) (v &0))) :=
    Dioph.pair_dioph dA4 (Dioph.pair_dioph (D&0) dB1)
  have h0 : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) 0 ∈ f (v &2).unpair.1} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ f x) dB0 dA3 ihf
  have hstep : Dioph {v : Vector3 ℕ 3 |
      ∀ k < (v &2).unpair.2,
        Nat.beta (v &0) (k + 1) ∈ g (Nat.pair (v &2).unpair.1 (Nat.pair k (Nat.beta (v &0) k)))} :=
    Dioph.vec_forall_lt_dioph dN3 (Dioph.dioph_comp2 (S := fun y x => y ∈ g x) dB1s dArg ihg)
  have hlast : Dioph {v : Vector3 ℕ 3 | Nat.beta (v &0) (v &2).unpair.2 = v &1} :=
    Dioph.beta_dioph (D&0) dN3 D= D&1
  exact ((D∃) 2 (h0 D∧ hstep D∧ hlast)).ext fun v => by
    -- Unfold `Vector3` membership produced by `D∃` and `D∧`.
    change (∃ u, Nat.beta u 0 ∈ f (v &1).unpair.1 ∧
      (∀ k < (v &1).unpair.2,
        Nat.beta u (k + 1) ∈ g (Nat.pair (v &1).unpair.1 (Nat.pair k (Nat.beta u k)))) ∧
      Nat.beta u (v &1).unpair.2 = v &0) ↔
      v &0 ∈ precAux f g (v &1).unpair.1 (v &1).unpair.2
    exact mem_prec_iff_exists_beta.symm

private theorem dioph_graph_rfind {f : ℕ →. ℕ}
    (ihf : Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)}) :
    Dioph {v : Vector3 ℕ 2 |
      v &0 ∈ Nat.rfind (fun n => (fun m => decide (m = 0)) <$> f (Nat.pair (v &1) n))} := by
  have hzero : Dioph {v : Vector3 ℕ 2 | 0 ∈ f (Nat.pair (v &1) (v &0))} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ f x) (D.0) (Dioph.pair_dioph (D&1) (D&0)) ihf
  have hbody : Dioph {v : Vector3 ℕ 4 | v &0 + 1 ∈ f (Nat.pair (v &3) (v &1))} :=
    Dioph.dioph_comp2 (S := fun y x => y ∈ f x) (D&0 D+ D.1) (Dioph.pair_dioph (D&3) (D&1)) ihf
  have hprev : Dioph {v : Vector3 ℕ 2 | ∀ k < v &0, ∃ m, m + 1 ∈ f (Nat.pair (v &1) k)} :=
    Dioph.vec_forall_lt_dioph (D&0) ((D∃) 3 hbody)
  exact (hzero D∧ hprev).ext fun v =>
    (mem_rfind_eq_zero_iff (f := f) (a := v &1) (y := v &0)).symm

namespace Nat.Partrec

/-- Every partial recursive function `f : ℕ →. ℕ` has a Diophantine graph. -/
theorem dioph_graph {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    Dioph {v : Vector3 ℕ 2 | v &0 ∈ f (v &1)} := by
  induction hf with
  | zero =>
    exact (D&0 D= D.0).ext fun v => by
      -- Unfold `Vector3` set membership and `PFun.pure` to `Part.some`.
      change v &0 = 0 ↔ v &0 ∈ Part.some 0
      exact Part.mem_some_iff.symm
  | succ =>
    exact (D&0 D= D&1 D+ D.1).ext fun v => by
      -- Unfold `Vector3` set membership and `PFun.coe_val` to `Part.some`.
      change v &0 = v &1 + 1 ↔ v &0 ∈ Part.some (v &1 + 1)
      exact Part.mem_some_iff.symm
  | left =>
    exact (D&0 D= Dioph.unpair_left_dioph (D&1)).ext fun v => by
      -- Unfold `Vector3` set membership and `PFun.coe_val` to `Part.some`.
      change v &0 = (v &1).unpair.1 ↔ v &0 ∈ Part.some (v &1).unpair.1
      exact Part.mem_some_iff.symm
  | right =>
    exact (D&0 D= Dioph.unpair_right_dioph (D&1)).ext fun v => by
      -- Unfold `Vector3` set membership and `PFun.coe_val` to `Part.some`.
      change v &0 = (v &1).unpair.2 ↔ v &0 ∈ Part.some (v &1).unpair.2
      exact Part.mem_some_iff.symm
  | pair _ _ ihf ihg => exact dioph_graph_pair ihf ihg
  | comp _ _ ihf ihg => exact dioph_graph_comp ihf ihg
  | prec _ _ ihf ihg =>
    exact (dioph_graph_prec ihf ihg).ext fun v => by
      -- Unfold `Vector3` set membership to match `precAux_eq_natRec`.
      change v &0 ∈ precAux _ _ (v &1).unpair.1 (v &1).unpair.2 ↔ _
      rw [precAux_eq_natRec]
      rfl
  | rfind _ ihf => exact dioph_graph_rfind ihf

end Nat.Partrec

namespace Dioph

/-- The standard `Encodable.encode` function on `Fin n → ℕ` (from `Encodable.finArrow` /
`Primcodable.finArrow`) is Diophantine. -/
theorem encode_finArrow_dioph :
    ∀ {n : ℕ}, DiophFn (@Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable)
  | 0 => (D.0).ext fun v => by
    have h0 : @Encodable.encode (Fin 0 → ℕ) Primcodable.finArrow.toEncodable (v ∘ some) = 0 := by
      -- Unfold `Primcodable.finArrow` and `List.Vector.encodable` to list encoding.
      change Encodable.encode (List.Vector.ofFn (v ∘ some)).toList = 0
      simp
    simp [h0]
  | n + 1 => by
    have ih := Dioph.reindex_diophFn Fin.succ (encode_finArrow_dioph (n := n))
    refine (pair_dioph (proj_dioph 0) ih D+ D.1).ext fun v => ?_
    have henc : ∀ x : Fin (n + 1) → ℕ,
        @Encodable.encode (Fin (n + 1) → ℕ) Primcodable.finArrow.toEncodable x =
          Nat.pair (x 0)
            (@Encodable.encode (Fin n → ℕ) Primcodable.finArrow.toEncodable (x ∘ Fin.succ)) + 1 :=
      fun x => by
        -- Unfold `Primcodable.finArrow` and `List.Vector.encodable` to list encoding.
        change Encodable.encode (List.Vector.ofFn x).toList =
          Nat.pair (x 0) (Encodable.encode (List.Vector.ofFn (x ∘ Fin.succ)).toList) + 1
        simp [List.Vector.toList_ofFn, List.ofFn_succ, Function.comp_def]
    simp [henc]

end Dioph

namespace Partrec

/-- Every partial recursive function `f : (Fin n → ℕ) →. ℕ` is Diophantine (`Dioph.DiophPFun f`). -/
theorem diophPFun {n : ℕ} {f : (Fin n → ℕ) →. ℕ} (hf : Partrec f) : Dioph.DiophPFun f := by
  let : Encodable (Fin n → ℕ) := Primcodable.finArrow.toEncodable
  have hg := Nat.Partrec.dioph_graph hf
  have hcomp : Dioph {v : Option (Fin n) → ℕ |
      v Option.none ∈ (Part.bind (Encodable.decode (α := Fin n → ℕ) (Encodable.encode (v ∘ some)))
        fun a => (f a).map Encodable.encode)} :=
    Dioph.dioph_comp2
      (S := fun y x => y ∈ Part.bind (Encodable.decode (α := Fin n → ℕ) x)
        fun a => (f a).map Encodable.encode)
      (Dioph.proj_dioph Option.none)
      (Dioph.reindex_diophFn some Dioph.encode_finArrow_dioph)
      hg
  exact hcomp.ext fun v => by
    simp [Encodable.encodek]
    rfl

end Partrec

namespace REPred

/-- Every recursively enumerable subset of `Fin n → ℕ` is Diophantine. -/
theorem dioph {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred fun x => x ∈ S) : Dioph S := by
  have hf : Partrec fun x : Fin n → ℕ => Part.assert (x ∈ S) fun _ => Part.some 0 :=
    hS.map (Computable.const 0).to₂
  exact (Dioph.dom_dioph hf.diophPFun).ext fun x => by
    -- Unfold `PFun.Dom` for the `Part.assert` partial function.
    change (Part.assert (x ∈ S) fun _ => Part.some 0).Dom ↔ x ∈ S
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

end REPred
